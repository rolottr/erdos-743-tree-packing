import Erdos743.Basics

/-! Arrange the smaller hub, the larger hub and the optional connector on
specified host vertices. The private leaves of the smaller hub use a prescribed set. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

variable {V : Type} [Fintype V] {G : SimpleGraph V} {a b : V}

noncomputable def leavesAt (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter fun u => G.Adj a u ∧ u ≠ b ∧ ¬G.Adj b u

@[simp] lemma mem_leavesAt {u : V} :
    u ∈ leavesAt G a b ↔ G.Adj a u ∧ u ≠ b ∧ ¬G.Adj b u := by
  simp [leavesAt]

lemma orient_cover (hc : TwoCover G) :
    ∃ a b : V, a ≠ b ∧ (∀ u v, G.Adj u v → u = a ∨ u = b ∨ v = a ∨ v = b) ∧
        2 * (leavesAt G a b).card + 2 ≤ Fintype.card V := by
  obtain ⟨a, b, hab, hs⟩ := hc
  have hd : Disjoint (leavesAt G a b) (leavesAt G b a) := by
    refine Finset.disjoint_left.mpr fun u hu hv => ?_
    exact (mem_leavesAt.mp hu).2.2 (mem_leavesAt.mp hv).1
  have hn : (leavesAt G a b).card + (leavesAt G b a).card + 2 ≤ Fintype.card V := by
    let s := leavesAt G a b ∪ leavesAt G b a
    have ha : a ∉ s := by simp [s]
    have hb : b ∉ s := by simp [s]
    have h := card_le_univ (insert a (insert b s))
    rw [card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hb,
        show s.card = _ from card_union_of_disjoint hd] at h
    omega
  by_cases h : (leavesAt G a b).card ≤ (leavesAt G b a).card
  · exact ⟨a, b, hab, hs, by omega⟩
  refine ⟨b, a, hab.symm, ?_, by omega⟩
  intro u v he
  specialize hs u v he
  tauto

omit [Fintype V] in
private lemma prescribe (σ : Equiv.Perm V) (s : Finset V) (u v : V)
    (hu : u ∉ s) (hv : ∀ i ∈ s, σ i ≠ v) :
    ∃ τ : Equiv.Perm V, τ u = v ∧ ∀ i ∈ s, τ i = σ i := by
  refine ⟨σ.trans (Equiv.swap (σ u) v), by simp, ?_⟩
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (σ.injective.ne (by rintro rfl; contradiction)) (hv i hi)

/-- Extend a matching on the small hub's private leaves by two individual
matches and, when there is a connector, a third one. -/
lemma align (ht : G.IsTree) (hab : a ≠ b) (x y z : V) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (Q : Finset V) (hq : (leavesAt G a b).card = Q.card)
    (hx : x ∉ Q) (hy : y ∉ Q) (hz : z ∉ Q) :
    ∃ g : Equiv.Perm V, g a = y ∧ g b = x ∧
      (∀ u, g u ∈ Q ↔ u ∈ leavesAt G a b) ∧
      ∀ u, G.Adj a u → G.Adj b u → g u = z := by
  let A := leavesAt G a b
  have ha : a ∉ A := by simp [A]
  have hb : b ∉ A := by simp [A]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq A Q hq
  have matchQ : ∀ u ∈ A, σ u ∈ Q := by
    intro u hu
    rw [← hσ]
    exact mem_map.mpr ⟨u, hu, rfl⟩
  obtain ⟨τ, hτ, keep⟩ := prescribe σ A a y ha
    (fun u hu he => hy (he ▸ matchQ u hu))
  obtain ⟨ρ, hρ, keep'⟩ := prescribe τ (insert a A) b x (by simp [hab.symm, hb]) (by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hτ ▸ hxy.symm
    rw [keep u hu]
    exact fun he => hx (he ▸ matchQ u hu))
  have hra : ρ a = y := (keep' a (mem_insert_self _ _)).trans hτ
  have hru : ∀ u ∈ A, ρ u = σ u := fun u hu =>
    (keep' u (mem_insert_of_mem hu)).trans (keep u hu)
  obtain ⟨g, ga, gb, gu, gc⟩ : ∃ g : Equiv.Perm V, g a = y ∧ g b = x ∧
      (∀ u ∈ A, g u = σ u) ∧ ∀ u, G.Adj a u → G.Adj b u → g u = z := by
    by_cases h : ∃ w, G.Adj a w ∧ G.Adj b w
    · obtain ⟨w, haw, hbw⟩ := h
      have hw : w ∉ A := fun hmem => (mem_leavesAt.mp hmem).2.2 hbw
      obtain ⟨g, gw, hg⟩ := prescribe ρ (insert a (insert b A)) w z
        (by simp [haw.symm.ne, hbw.symm.ne, hw]) (by
          intro u hu
          rcases mem_insert.mp hu with rfl|hu
          · rwa [hra]
          rcases mem_insert.mp hu with rfl|hu
          · rwa [hρ]
          rw [hru u hu]
          exact fun he => hz (he ▸ matchQ u hu))
      refine ⟨g, (hg a (by simp)).trans hra, (hg b (by simp)).trans hρ, ?_, ?_⟩
      · exact fun u hu => (hg u (by simp [hu])).trans (hru u hu)
      · intro u heu hev
        rw [connector_unique ht hab heu hev haw hbw, gw]
    · exact ⟨ρ, hra, hρ, hru, fun u heu hev => (h ⟨u, heu, hev⟩).elim⟩
  refine ⟨g, ga, gb, ?_, gc⟩
  intro u
  constructor
  · intro hu
    rw [← hσ] at hu
    obtain ⟨v, hv, he⟩ := mem_map.mp hu
    have : v = u := g.injective ((gu v hv).trans he)
    exact this ▸ hv
  · intro hu
    rw [gu u hu]
    exact matchQ u hu

end Erdos743
