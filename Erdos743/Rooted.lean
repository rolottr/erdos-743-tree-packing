import Erdos743.TwoStage

/-! Delete a root and its immediate leaves. The remaining forest is small
when the root has large degree. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Hub

open Spider

variable {V : Type}

variable {k : ℕ} {G : SimpleGraph (Fin k)}

structure Rooted (G : SimpleGraph (Fin k)) where
  tree : G.IsTree
  root : Fin k
  par : Fin k → Fin k
  down : ∀ v, v ≠ root → G.Adj v (par v) ∧ G.dist (par v) root + 1 = G.dist v root
  cover : ∀ x y, G.Adj x y → (x ≠ root ∧ par x = y) ∨ (y ≠ root ∧ par y = x)

namespace Rooted

private lemma closer (ht : G.IsTree) {r v : Fin k} (hn : v ≠ r) :
    ∃ p, G.Adj v p ∧ G.dist p r + 1 = G.dist v r := by
  obtain ⟨w, hw⟩ := ht.connected.exists_walk_length_eq_dist v r
  cases w with
  | nil => exact (hn rfl).elim
  | @cons _ p _ e w =>
    refine ⟨p, e, ?_⟩
    rw [Walk.length_cons] at hw
    have := SimpleGraph.dist_le w
    have h := ht.dist_eq_dist_add_one_of_adj r e
    rw [dist_comm (u := r) (v := v), dist_comm (u := r) (v := p)] at h
    omega

/-- Orient the edges by choosing a neighbor closer to the root. The tree
edge count ensures these choices account for every edge. -/
noncomputable def ofTree (ht : G.IsTree) (r : Fin k) : Rooted G := by
  let p := fun v : Fin k => if h : v ≠ r then (closer ht h).choose else r
  have hp : ∀ v, v ≠ r → G.Adj v (p v) ∧ G.dist (p v) r + 1 = G.dist v r := by
    intro v h
    simpa only [p, dite_eq_left h] using (closer ht h).choose_spec
  refine ⟨ht,r,p,hp,?_⟩
  let f := fun v => s(v,p v)
  have hi : Set.InjOn f ↑(univ.erase r) := by
    intro u hu v hv e
    have h1 := (hp u (mem_erase.mp hu).1).2
    have h2 := (hp v (mem_erase.mp hv).1).2
    rcases Sym2.eq_iff.mp e with h|⟨h,h'⟩
    · exact h.1
    · rw [h'] at h1
      rw [← h] at h2
      omega
  have hs : (univ.erase r).image f ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr (hp _ (mem_erase.mp hv).1).1
  have eq := eq_of_subset_of_card_le hs (by
    rw [card_image_of_injOn hi, card_erase_of_mem (mem_univ r), card_univ]
    have := ht.card_edgeFinset
    simp at this ⊢
    omega)
  intro x y he
  have hm : s(x,y) ∈ (univ.erase r).image f := eq.symm ▸ mem_edgeFinset.mpr he
  obtain ⟨z,hz,hxy⟩ := mem_image.mp hm
  rcases Sym2.eq_iff.mp hxy with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨(mem_erase.mp hz).1,h⟩
  · exact .inr ⟨(mem_erase.mp hz).1,h⟩

variable (R : Rooted G)

noncomputable def depth (v : Fin k) := G.dist v R.root

noncomputable def far : Finset (Fin k) := univ.erase R.root \ G.neighborFinset R.root

noncomputable def core := R.far ∪ R.far.image R.par

lemma far_iff (v : Fin k) : v ∈ R.far ↔ v ≠ R.root ∧ ¬G.Adj R.root v := by
  simp [far]

lemma far_card : R.far.card = k - 1 - G.degree R.root := by
  have hs : G.neighborFinset R.root ⊆ univ.erase R.root := by
    intro v hv
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hv).symm.ne, mem_univ _⟩
  rw [far, card_sdiff_of_subset hs, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, G.card_neighborFinset_eq_degree]

lemma core_bound : R.core.card ≤ 2 * R.far.card := by
  unfold core
  exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)

lemma root_parent {v : Fin k} (h : G.Adj R.root v) : R.par v = R.root :=
  ((R.cover R.root v h).resolve_left (fun e => e.1 rfl)).2

lemma parent_ne {v : Fin k} (h : v ∈ R.far) : R.par v ≠ R.root := by
  obtain ⟨hv,hn⟩ := (R.far_iff v).mp h
  exact fun e => hn (e ▸ (R.down v hv).1.symm : G.Adj R.root v)

lemma core_ne {v : Fin k} (h : v ∈ R.core) : v ≠ R.root := by
  rcases mem_union.mp h with h|h
  · exact ((R.far_iff v).mp h).1
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  exact R.parent_ne hu

lemma both_core {v : Fin k} (h : v ∈ R.far) : v ∈ R.core ∧ R.par v ∈ R.core :=
  ⟨mem_union_left _ h, mem_union_right _ (mem_image_of_mem _ h)⟩

lemma direct {v : Fin k} (hv : v ≠ R.root) (h : v ∉ R.core) :
    Pendant G R.root v := by
  have hadj : G.Adj R.root v := by
    by_contra hn
    exact h (R.both_core ((R.far_iff v).mpr ⟨hv,hn⟩)).1
  refine ⟨hadj, fun w he => ?_⟩
  rcases R.cover v w he with hp|⟨hw,hp⟩
  · exact hp.2.symm.trans (R.root_parent hadj)
  have hw' : w ∈ R.far := (R.far_iff _).mpr ⟨hw,fun e => hv (hp.symm.trans (R.root_parent e))⟩
  exact (h (hp ▸ (R.both_core hw').2)).elim

lemma height (v : Fin k) : R.depth v ≤ R.far.card + 1 := by
  have level : ∀ w : Fin k, ∀ j ≤ R.depth w, ∃ u, R.depth u = j := by
    intro w
    induction w using WellFounded.induction (measure R.depth).wf with
    | h w ih =>
      intro j hj
      by_cases e : j = R.depth w
      · exact ⟨w,e.symm⟩
      have hw : w ≠ R.root := by
        intro h
        subst w
        simp [depth] at hj e
        omega
      have hs : R.depth (R.par w) + 1 = R.depth w := (R.down _ hw).2
      exact ih (R.par w) (show R.depth (R.par w) < R.depth w by omega) j (by omega)
  have hsub : Icc 2 (R.depth v) ⊆ R.far.image R.depth := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    obtain ⟨w,hw⟩ := level v j hj'
    refine mem_image.mpr ⟨w,(R.far_iff _).mpr ⟨?_,?_⟩,hw⟩
    · rintro rfl
      simp [depth] at hw
      omega
    · intro he
      have : R.depth w = 1 := dist_eq_one_iff_adj.mpr he.symm
      omega
  have h := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Icc] at h
  omega

end Rooted

end Hub

end Erdos743
