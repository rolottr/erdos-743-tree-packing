import Erdos743.Spiders

/-! A statement in standard graph-theoretic terms. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Spider

variable {ι V : Type}

variable {k : ℕ} {G : SimpleGraph (Fin k)} {r : Fin k}

/-- Each vertex is within distance two of the root. Off the root the tree
does not branch, and the number of distance-two vertices is bounded. -/
def ShortArms (G : SimpleGraph (Fin k)) : Prop :=
  ∃ r, (∀ v, G.dist r v ≤ 2) ∧ (∀ v, v ≠ r → G.degree v ≤ 2) ∧
    4 * (k - 1 - G.degree r) ≤ k - 1

private lemma tip_ne {v : Fin k} (h : G.dist r v = 2) : r ≠ v := by
  rintro rfl
  simp at h

private lemma tip_pendant (ht : G.IsTree) (hrad : ∀ v, G.dist r v ≤ 2)
    {u v : Fin k} (hu : G.Adj r u) (hv : G.Adj u v) (hd : G.dist r v = 2) :
    Pendant G u v := by
  refine ⟨hv, fun w hw => ?_⟩
  have hn := ht.dist_ne_of_adj r hw
  have hp : G.dist r w ≠ 0 := by
    intro he
    have := (ht.connected.dist_eq_zero_iff.mp he)
    subst w
    have := dist_eq_one_iff_adj.mpr hw.symm
    omega
  have := hrad w
  exact connector_unique ht (tip_ne hd) (dist_eq_one_iff_adj.mp (by omega)) hw hu hv.symm

private lemma branch_unique (hdeg : ∀ v, v ≠ r → G.degree v ≤ 2)
    {u v w : Fin k} (hu : G.Adj r u) (hv : G.Adj u v) (hw : G.Adj u w)
    (hd : G.dist r v = 2) (he : G.dist r w = 2) : v = w := by
  by_contra hn
  have hsub : ({r,v,w} : Finset (Fin k)) ⊆ G.neighborFinset u := by
    simp [insert_subset_iff, hu.symm, hv, hw]
  have hc := (card_le_card hsub).trans ((G.card_neighborFinset_eq_degree u).le.trans
    (hdeg _ hu.symm.ne))
  simp [tip_ne hd, tip_ne he, hn] at hc

lemma ShortArms.quarter (ht : G.IsTree) (hs : ShortArms G) : QuarterSpider G := by
  obtain ⟨r,hrad,hdeg,hs⟩ := hs
  let A := univ.filter (fun e : Fin k × Fin k =>
    G.Adj r e.1 ∧ G.Adj e.1 e.2 ∧ G.dist r e.2 = 2)
  have mem : ∀ e, e ∈ A ↔ G.Adj r e.1 ∧ G.Adj e.1 e.2 ∧ G.dist r e.2 = 2 :=
    fun e => by simp [A]
  have pen : ∀ e ∈ A, Pendant G e.1 e.2 := by
    intro e he
    obtain ⟨h,h',hd⟩ := (mem e).mp he
    exact tip_pendant ht hrad h h' hd
  have same : ∀ e ∈ A, ∀ f ∈ A, e.2 = f.2 → e = f := by
    intro e he f hf h
    exact Prod.ext ((pen f hf).2 _ (h ▸ (pen e he).1.symm : G.Adj f.2 e.1)) h
  have mat : Matching A := by
    refine ⟨fun e he => (pen e he).1.ne, ?_⟩
    rintro ⟨a,b⟩ he ⟨c,d⟩ hf x hx hy
    obtain ⟨ha,hb,hb'⟩ := (mem _).mp he
    obtain ⟨hc,hd,hd'⟩ := (mem _).mp hf
    change x = a ∨ x = b at hx
    change x = c ∨ x = d at hy
    have h1 := dist_eq_one_iff_adj.mpr ha
    have h2 := dist_eq_one_iff_adj.mpr hc
    simp only at ha hb hb' hc hd hd' h1 h2
    rcases hx with rfl|rfl <;> rcases hy with h|h
    · subst c
      exact Prod.ext rfl (branch_unique hdeg ha hb hd hb' hd')
    · subst d
      omega
    · subst c
      omega
    · exact same _ he _ hf h
  have br : ∀ x y, G.Adj x y → G.dist r x < G.dist r y → Branch G r A x y := by
    intro x y he hxy
    by_cases h : r = x
    · subst x
      right
      refine ⟨rfl, ?_⟩
      by_cases hw : ∃ w, G.Adj y w ∧ r ≠ w
      · obtain ⟨w,hw,hn⟩ := hw
        have h1 := ht.dist_ne_of_adj r hw
        have h2 := dist_eq_one_iff_adj.mpr he
        have h3 := hrad w
        have h4 : G.dist r w ≠ 0 := mt ht.connected.dist_eq_zero_iff.mp hn
        exact .inr ⟨w, (mem _).mpr ⟨he,hw,show G.dist r w = 2 by omega⟩⟩
      · exact .inl ⟨he, fun w h' => (Classical.byContradiction fun h => hw ⟨w,h',Ne.symm h⟩)⟩
    have h1 : G.dist r x ≠ 0 := mt ht.connected.dist_eq_zero_iff.mp h
    have h2 := hrad y
    exact .inl ((mem _).mpr ⟨dist_eq_one_iff_adj.mp (show G.dist r x = 1 by omega),
      he,show G.dist r y = 2 by omega⟩)
  have cover : ∀ x y, G.Adj x y → Branch G r A x y ∨ Branch G r A y x := by
    intro x y h
    exact (lt_or_gt_of_ne (ht.dist_ne_of_adj r h)).imp (br x y h) (br y x h.symm)
  have off : ∀ e ∈ A, ¬Ends e r := by
    intro e he
    obtain ⟨hu,_,hd⟩ := (mem _).mp he
    exact not_or.mpr ⟨hu.ne, tip_ne hd⟩
  have sub : G.neighborFinset r ⊆ univ.erase r := by
    intro v hv
    exact mem_erase.mpr ⟨((G.mem_neighborFinset r v).mp hv).symm.ne, mem_univ _⟩
  have hcard : A.card ≤ ((univ.erase r) \ G.neighborFinset r).card := by
    refine card_le_card_of_injOn Prod.snd ?_ (fun e he f hf h => same _ he _ hf h)
    intro e he
    have hd := ((mem _).mp he).2.2
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(tip_ne hd).symm, mem_univ _⟩, ?_⟩
    intro h
    have := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset r _).mp h)
    omega
  rw [card_sdiff_of_subset sub, card_erase_of_mem (mem_univ r), card_univ,
    Fintype.card_fin, G.card_neighborFinset_eq_degree] at hcard
  exact ⟨⟨r,A,mat,off,pen,fun e he => ((mem e).mp he).1,cover⟩,
    (Nat.mul_le_mul_left 4 hcard).trans hs⟩

end Spider

theorem erdos_743_two_spiders (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Spider.ShortArms (T k)) :
    IsPacking n (Set.Icc 2 n) T :=
  erdos_743_quarter_spiders n T ht (fun k hk => (hs k hk).quarter (ht k hk))

end Erdos743
