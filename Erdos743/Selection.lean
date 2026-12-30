import Erdos743.Host

/-! Select whole color neighborhoods of prescribed combined size. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

structure Selection {ι : Type} {m : ℕ} (H : ι → SimpleGraph (Fin m)) (p : ℕ) where
  y : Fin m
  z : Fin m
  c : ι
  s : Finset ι
  P : Finset (Fin m)
  edge : (H c).Adj y z
  leaf : ∀ u, (H c).Adj z u → u = y
  avoid : c ∉ s
  size : P.card = p
  mem : ∀ u, u ∈ P ↔ ∃ i ∈ s, (H i).Adj y u

variable {m p : ℕ} {ι : Type} {H : ι → SimpleGraph (Fin m)}

lemma Selection.not_y (d : Selection H p) : d.y ∉ d.P := by
  intro hy
  obtain ⟨i, _, he⟩ := (d.mem _).mp hy
  exact he.ne rfl

lemma Selection.not_z (d : Selection H p) (hu : UniqueEdges H) : d.z ∉ d.P := by
  intro hz
  obtain ⟨i, hi, he⟩ := (d.mem _).mp hz
  exact d.avoid ((hu i d.c _ _ he d.edge) ▸ hi)

lemma select_neighborhoods (hu : UniqueEdges H) (y z : Fin m) (c : ι)
    (hedge : (H c).Adj y z) (hleaf : ∀ u, (H c).Adj z u → u = y)
    (R : Finset ι) (hc : c ∈ R)
    (hfreq : m = 2 ∨ m < 2 * R.card)
    (hne : ∀ i ∈ R, ∃ u, (H i).Adj y u)
    (hp : 2 * p + 1 ≤ m) : Nonempty (Selection H p) := by
  let N := fun i => (H i).neighborFinset y
  have hd : ∀ S : Finset ι, (S.biUnion N).card = ∑ i ∈ S, (N i).card := by
    intro S
    apply card_biUnion
    intro i _ j _ hne'
    exact Finset.disjoint_left.mpr fun u hi hj =>
      hne' (hu i j _ _ ((H i).mem_neighborFinset y u |>.mp hi)
        ((H j).mem_neighborFinset y u |>.mp hj))
  have pos : ∀ i ∈ R, 0 < (N i).card := by
    intro i hi
    obtain ⟨u, heu⟩ := hne i hi
    exact card_pos.mpr ⟨u, ((H i).mem_neighborFinset _ _).mpr heu⟩
  have htotal : ∑ i ∈ R, (N i).card ≤ m - 1 := by
    rw [← hd]
    have hsub : R.biUnion N ⊆ univ.erase y := by
      intro u hu'
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu'
      exact mem_erase.mpr ⟨((H i).mem_neighborFinset y u |>.mp hi).symm.ne, mem_univ _⟩
    simpa using card_le_card hsub
  obtain ⟨s, hs, hsize⟩ : ∃ s ⊆ R.erase c, ∑ i ∈ s, (N i).card = p := by
    rcases hfreq with h2|hgt
    · exact ⟨∅, empty_subset _, by rw [sum_empty]; omega⟩
    have hc' := pos c hc
    have hsum := R.add_sum_erase (fun i => (N i).card) hc
    have hcard := card_erase_add_one hc
    have hp' : ∀ i ∈ R.erase c, 0 < (N i).card :=
      fun i hi => pos i (mem_of_mem_erase hi)
    have hcount := sum_ge_count _ (fun i => (N i).card) hp'
    exact complete_sums (fun i => (N i).card) _ hp' (by omega) p (by omega)
  refine ⟨⟨y, z, c, s, s.biUnion N, hedge, hleaf, fun h => notMem_erase c R (hs h),
    (hd s).trans hsize, ?_⟩⟩
  intro u
  simp [N]

lemma choose_selection {T : (k : ℕ) → SimpleGraph (Fin k)} (hm : 2 ≤ m)
    (ht : ∀ i : Ix m, (T i.val).IsTree) (hc : ∀ i : Ix m, TwoCover (T i.val))
    (f : (i : Ix m) → Fin i.val ↪ Fin m)
    (hu : UniqueEdges (fun i => (T i.val).map (f i))) (hp : 2 * p + 1 ≤ m) :
    Nonempty (Selection (fun i => (T i.val).map (f i)) p) := by
  obtain ⟨y, hfreq, c, z, he, hz⟩ := frequent_support hm ht hc f hu
  refine select_neighborhoods hu y z c he hz (appearances f y) ?_ hfreq ?_ hp
  · obtain ⟨u, v, _, hu', _⟩ := (map_adj _ _ _ _).mp he
    exact mem_filter.mpr ⟨mem_univ _, u, hu'⟩
  · intro i hi
    obtain ⟨u, rfl⟩ := (mem_filter.mp hi).2
    have hi2 : 2 ≤ i.val := i.property.1
    have : Nontrivial (Fin i.val) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    obtain ⟨v, hv⟩ := (ht i).connected.preconnected.exists_adj_of_nontrivial u
    exact ⟨f i v, map_adj_apply.mpr hv⟩

end Erdos743
