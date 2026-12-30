import Erdos743.Basics

/-! The colors in any packing of the earlier trees cover every edge. A vertex
with many incident colors can be chosen next to a leaf of one of them. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

abbrev Ix (m : ℕ) := ↥(Set.Icc 2 m)

def UniqueEdges {ι V : Type} (H : ι → SimpleGraph V) : Prop :=
  ∀ i j u v, (H i).Adj u v → (H j).Adj u v → i = j

variable {m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

lemma packing_iff :
    IsPacking m (Set.Icc 2 m) T ↔
      ∃ f : (i : Ix m) → Fin i.val ↪ Fin m,
        UniqueEdges (fun i => (T i.val).map (f i)) := by
  constructor
  · rintro ⟨f, hf, hd⟩
    refine ⟨fun i => ⟨f i, hf i⟩, ?_⟩
    intro i j u v hi hj
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact ((Set.disjoint_left.mp (hd i j h)) (a := s(u, v)) hi hj).elim
    · exact Subtype.ext h
    · exact ((Set.disjoint_left.mp (hd j i h)) (a := s(u, v)) hj hi).elim
  · rintro ⟨f, hf⟩
    refine ⟨fun i => f i, fun i => (f i).injective, ?_⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    intro e
    induction e with
    | _ u v =>
      intro hi hj
      exact hij.ne (congrArg Subtype.val (hf i j u v hi hj))

private lemma edge_count (m : ℕ) :
    ∑ i : Ix m, (i.val - 1) = m.choose 2 := by
  rw [← sum_subtype (Icc 2 m) (p := fun i => i ∈ Set.Icc 2 m)
    (fun i => by simp) (fun i => i - 1)]
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      simp
    rw [sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ, Nat.choose_one_right]
    exact Nat.add_comm _ _

lemma sum_orders (hm : 1 ≤ m) : 2 * ∑ i : Ix m, i.val = m * (m + 1) - 2 := by
  rw [← sum_subtype (Icc 2 m) (p := fun i => i ∈ Set.Icc 2 m)
    (fun i => by simp) (fun i => i)]
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      simp
    rw [sum_Icc_succ_top (by omega), mul_add 2, ih (by omega)]
    have : 2 ≤ m * (m + 1) := by nlinarith [show 1 ≤ m by omega]
    rw [← Nat.sub_add_comm this]
    congr 1
    ring

lemma ix_card (m : ℕ) : Fintype.card (Ix m) = m + 1 - 2 := by
  simp [Ix]

lemma covers_complete (ht : ∀ i : Ix m, (T i.val).IsTree)
    (f : (i : Ix m) → Fin i.val ↪ Fin m)
    (hu : UniqueEdges (fun i => (T i.val).map (f i))) :
    ∀ x y, x ≠ y → ∃ i, ((T i.val).map (f i)).Adj x y := by
  let E := fun i : Ix m => ((T i.val).map (f i)).edgeFinset
  have hdis : (↑(univ : Finset (Ix m)) : Set (Ix m)).PairwiseDisjoint E := by
    intro i _ j _ hne
    refine Finset.disjoint_left.mpr ?_
    intro e hi hj
    have h1 := mem_edgeFinset.mp hi
    have h2 := mem_edgeFinset.mp hj
    induction e with
    | _ u v => exact hne (hu i j u v h1 h2)
  have he : univ.biUnion E = (⊤ : SimpleGraph (Fin m)).edgeFinset := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      exact mem_edgeFinset.mpr (edgeSet_mono le_top (mem_edgeFinset.mp hi))
    · rw [card_biUnion hdis, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin,
          ← edge_count]
      apply le_of_eq
      refine sum_congr rfl fun i _ => ?_
      have hc : (E i).card = (T i.val).edgeFinset.card := by
        convert! card_edgeFinset_map (f i) (T i.val) using 3
      rw [hc]
      have h := (ht i).card_edgeFinset
      rw [Fintype.card_fin] at h
      omega
  intro x y hxy
  have h : s(x, y) ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset :=
    mem_edgeFinset.mpr ((top_adj x y).mpr hxy)
  rw [← he] at h
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
  exact ⟨i, mem_edgeFinset.mp hi⟩

lemma supported_map {U V : Type} {G : SimpleGraph U} (f : U ↪ V)
    {u : U} (hs : Supported G u) : Supported (G.map f) (f u) := by
  obtain ⟨z, he, hz⟩ := hs
  refine ⟨f z, map_adj_apply.mpr he, ?_⟩
  intro x hx
  obtain ⟨a, b, hab, ha, rfl⟩ := (map_adj _ _ _ _).mp hx
  have := f.injective ha
  subst a
  exact congrArg f (hz b hab)

noncomputable def appearances (f : (i : Ix m) → Fin i.val ↪ Fin m) (y : Fin m) :
    Finset (Ix m) := univ.filter fun i => ∃ u, f i u = y

lemma total_appearances (f : (i : Ix m) → Fin i.val ↪ Fin m) :
    ∑ y, (appearances f y).card = ∑ i : Ix m, i.val := by
  simp only [appearances, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_boole, Nat.cast_id]
  have he : univ.filter (fun y => ∃ u, f i u = y) = univ.image (f i) := by
    ext y
    simp
  rw [he, card_image_of_injective _ (f i).injective, card_univ, Fintype.card_fin]

private lemma support_two (hm : 2 ≤ m) (ht : ∀ i : Ix m, (T i.val).IsTree)
    (f : (i : Ix m) → Fin i.val ↪ Fin m)
    (y : Fin m) (hy : (⟨2, le_rfl, hm⟩ : Ix m) ∈ appearances f y) :
    ∃ i : Ix m, Supported ((T i.val).map (f i)) y := by
  let i : Ix m := ⟨2, le_rfl, hm⟩
  obtain ⟨u, rfl⟩ := (mem_filter.mp hy).2
  have ht2 : (T 2).IsTree := ht i
  obtain ⟨z, hz⟩ := ht2.connected.preconnected.exists_adj_of_nontrivial u
  refine ⟨i, supported_map (f i) ⟨z, hz, ?_⟩⟩
  intro v hv
  have hh : i.val = 2 := rfl
  have h1 : (u : Fin 2) ≠ z := hz.ne
  have h2 : (v : Fin 2) ≠ z := hv.symm.ne
  change (v : Fin 2) = u
  omega

/-- A supported vertex occurring in more than half of all rows, with the
small order-two exception stated explicitly. -/
lemma frequent_support (hm : 2 ≤ m) (ht : ∀ i : Ix m, (T i.val).IsTree)
    (hc : ∀ i : Ix m, TwoCover (T i.val)) (f : (i : Ix m) → Fin i.val ↪ Fin m)
    (hu : UniqueEdges (fun i => (T i.val).map (f i))) :
    ∃ y : Fin m, (m = 2 ∨ m < 2 * (appearances f y).card) ∧
        ∃ i : Ix m, Supported ((T i.val).map (f i)) y := by
  let Good := fun y => ∃ i : Ix m, Supported ((T i.val).map (f i)) y
  let j : Ix m := ⟨2, le_rfl, hm⟩
  by_cases hm2 : m = 2
  · refine ⟨f j (0 : Fin 2), .inl hm2, support_two hm ht f _ ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, 0, rfl⟩
  have pair : ∀ x y, x ≠ y → Good x ∨ Good y := by
    intro x y hxy
    obtain ⟨i, hi⟩ := covers_complete ht f hu x y hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := (map_adj _ _ _ _).mp hi
    rcases support_of_edge (ht i) (hc i) huv with h|h
    · exact .inl ⟨i, supported_map _ h⟩
    · exact .inr ⟨i, supported_map _ h⟩
  by_contra hn
  have bound : ∀ y, Good y → 2 * (appearances f y).card ≤ m := by
    intro y hy
    exact le_of_not_gt (fun h => hn ⟨y, .inr h, hy⟩)
  obtain ⟨b, hb, rest⟩ : ∃ b : Fin m, (appearances f b).card ≤ m - 2 ∧
      ∀ y, y ≠ b → Good y := by
    by_cases all : ∀ y, Good y
    · refine ⟨⟨0, by omega⟩, ?_, fun y _ => all y⟩
      have hh := bound ⟨0, by omega⟩ (all _)
      omega
    · obtain ⟨b, hb⟩ := not_forall.mp all
      have hmiss : j ∉ appearances f b := fun h => hb (support_two hm ht f b h)
      have hsub : appearances f b ⊆ univ.erase j :=
        fun y hy => mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩
      refine ⟨b, ?_, fun y he => (pair y b he).resolve_right hb⟩
      have hh := card_le_card hsub
      rw [card_erase_of_mem (mem_univ _), card_univ, ix_card] at hh
      omega
  have he := sum_le_sum (s := univ.erase b)
    (f := fun y => 2 * (appearances f y).card) (g := fun _ => m)
    (fun y hy => bound y (rest y (mem_erase.mp hy).1))
  rw [← mul_sum, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin] at he
  have hh := univ.add_sum_erase (fun y => (appearances f y).card) (mem_univ b)
  rw [total_appearances] at hh
  have ho := sum_orders (show 1 ≤ m by omega)
  have hmul : (m - 1) * m + 2 * m = m * (m + 1) := by
    rw [Nat.sub_mul, one_mul, ← Nat.sub_add_comm (show m ≤ m * m by nlinarith)]
    apply Nat.sub_eq_of_eq_add
    ring
  omega

end Erdos743
