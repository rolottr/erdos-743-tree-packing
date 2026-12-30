import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Packing trees covered by two vertices

The definition of IsPacking is from the Formal Conjectures Authors (2026),
FormalConjectures/ErdosProblems/743.lean, Apache 2.0, blob
f75e4705fd6608668dd590e2da5374f9c9a565ce.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

/-- Two distinct vertices meet every edge. One of them may be redundant. -/
def TwoCover {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ a b : V, a ≠ b ∧ ∀ u v, G.Adj u v → u = a ∨ u = b ∨ v = a ∨ v = b

/-- Some neighbor of y has y as its only neighbor. -/
def Supported {V : Type} (G : SimpleGraph V) (y : V) : Prop :=
  ∃ z, G.Adj y z ∧ ∀ u, G.Adj z u → u = y

variable {V : Type} {G : SimpleGraph V} {a b u v : V}

private lemma twoStep (hab : a ≠ b) (ha : G.Adj a u) (hb : G.Adj b u) :
    (Walk.cons ha (Walk.cons hb.symm .nil)).IsPath := by
  simp [Walk.cons_isPath_iff, ha.ne, hb.symm.ne, hab]

lemma connector_unique (ht : G.IsTree) (hab : a ≠ b) (ha : G.Adj a u) (hb : G.Adj b u)
    (ha' : G.Adj a v) (hb' : G.Adj b v) : u = v := by
  have he := (ht.isAcyclic.subsingleton_path a b).elim ⟨_, twoStep hab ha hb⟩ ⟨_, twoStep hab ha' hb'⟩
  have h := congrArg (fun p : G.Path a b => p.val.support) he
  simpa using h

lemma connector_not_adjacent (ht : G.IsTree) (hab : a ≠ b) (ha : G.Adj a u)
    (hb : G.Adj b u) : ¬G.Adj a b := by
  intro he
  have hp : (Walk.cons he .nil).IsPath := by simp [Walk.cons_isPath_iff, hab]
  have h := (ht.isAcyclic.subsingleton_path a b).elim ⟨_, twoStep hab ha hb⟩ ⟨_, hp⟩
  have hs := congrArg (fun p : G.Path a b => p.val.support) h
  simp at hs

private lemma hub_support (ht : G.IsTree) (hab : a ≠ b)
    (cover : ∀ i j, G.Adj i j → i = a ∨ i = b ∨ j = a ∨ j = b)
    (hu : G.Adj a u) : Supported G a ∨ Supported G u := by
  by_cases hs : Supported G a
  · exact .inl hs
  have aux : ∀ w, G.Adj a w → w = b ∨ G.Adj b w := by
    intro w hw
    by_cases h : w = b
    · exact .inl h
    right
    by_contra hn
    refine hs ⟨w, hw, fun t ht' => ?_⟩
    rcases cover w t ht' with e|e|e|e
    · exact (hw.ne e.symm).elim
    · exact (h e).elim
    · exact e
    · exact (hn (e ▸ ht'.symm)).elim
  refine .inr ⟨a, hu.symm, fun w hw => ?_⟩
  rcases aux w hw with rfl|hw'
  · rcases aux u hu with e|hu'
    · exact e.symm
    · exact (connector_not_adjacent ht hab hu hu' hw).elim
  · rcases aux u hu with rfl|hu'
    · exact (connector_not_adjacent ht hab hw hw' hu).elim
    · exact connector_unique ht hab hw hw' hu hu'

lemma support_of_edge (ht : G.IsTree) (hc : TwoCover G) (he : G.Adj u v) :
    Supported G u ∨ Supported G v := by
  obtain ⟨a, b, hab, h⟩ := hc
  have h' : ∀ i j, G.Adj i j → i = b ∨ i = a ∨ j = b ∨ j = a := by
    intro i j hij
    specialize h i j hij
    tauto
  rcases h u v he with rfl | rfl | rfl | rfl
  · exact hub_support ht hab h he
  · exact hub_support ht hab.symm h' he
  · exact (hub_support ht hab h he.symm).symm
  · exact (hub_support ht hab.symm h' he.symm).symm

lemma sum_ge_count {ι : Type} (s : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ s, 0 < d i) :
    s.card ≤ ∑ i ∈ s, d i := by
  simpa using (sum_le_sum (s := s) (f := fun _ => 1) (g := d) hd)

/-- Positive integer parts of total less than twice the count have no gap in
their subset sums. Remove a part of weight at least two until all are ones. -/
lemma complete_sums {ι : Type} (d : ι → ℕ) (s : Finset ι)
    (hd : ∀ i ∈ s, 0 < d i) (hs : ∑ i ∈ s, d i < 2 * s.card)
    (p : ℕ) (hp : p ≤ ∑ i ∈ s, d i) :
    ∃ t ⊆ s, ∑ i ∈ t, d i = p := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, 2 ≤ d i
    · obtain ⟨i, hi, hi2⟩ := h
      have hsum := s.add_sum_erase d hi
      have hcard := card_erase_add_one hi
      have hd' : ∀ j ∈ s.erase i, 0 < d j := fun j hj => hd j (mem_of_mem_erase hj)
      have hlo := sum_ge_count _ d hd'
      have hrec := ih (s.erase i) (erase_ssubset hi) hd' (by omega)
      by_cases hle : p ≤ ∑ j ∈ s.erase i, d j
      · obtain ⟨t, hts, ht⟩ := hrec p hle
        exact ⟨t, hts.trans (erase_subset _ _), ht⟩
      · obtain ⟨t, hts, ht⟩ := hrec (p - d i) (by omega)
        have hit : i ∉ t := fun hmem => notMem_erase i s (hts hmem)
        refine ⟨insert i t, insert_subset hi (hts.trans (erase_subset _ _)), ?_⟩
        rw [sum_insert hit, ht]
        omega
    · have h1 : ∀ i ∈ s, d i = 1 := by
        intro i hi
        have := hd i hi
        have : ¬2 ≤ d i := fun hi2 => h ⟨i, hi, hi2⟩
        omega
      have he : ∑ i ∈ s, d i = s.card := by
        rw [sum_congr rfl h1]
        simp
      obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show p ≤ s.card by omega)
      refine ⟨t, hts, ?_⟩
      rw [sum_congr rfl (fun i hi => h1 i (hts hi))]
      simp [ht]

end Erdos743
