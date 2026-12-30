import Erdos743.Hubs

/-! A linear degree-defect allowance for fixed height. -/
open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Hub

open Spider

variable {V : Type}

variable {m H : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

lemma sum_edges_le_square (m : ℕ) : 2 * ∑ i : Ix m, (i.val - 1) ≤ m^2 := by
  rw [← sum_subtype (Icc 2 m) (p := fun i => i ∈ Set.Icc 2 m)
    (fun i => by simp) (fun i => i - 1)]
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      simp
    rw [sum_Icc_succ_top (by omega), mul_add, Nat.add_sub_cancel]
    nlinarith

def BoundedHeight {k : ℕ} (H : ℕ) (G : SimpleGraph (Fin k)) : Prop :=
  ∃ r : Fin k, (∀ v, G.dist r v ≤ H) ∧ 6 * H * (k - 1 - G.degree r) ≤ k - 1

lemma extend_height (hm : 0 < m) (hH : 0 < H)
    (ht : ∀ k ∈ Set.Icc 2 (m+1), (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 (m+1), BoundedHeight H (T k))
    (hprev : IsPacking m (Set.Icc 2 m) T) :
    IsPacking (m+1) (Set.Icc 2 (m+1)) T := by
  have ex : ∀ i : Ix (m+1), ∃ L : Rooted (T i.val),
      (∀ v, L.depth v ≤ H) ∧ 3 * H * L.core.card ≤ i.val - 1 := by
    intro i
    obtain ⟨r,hh,hr⟩ := hs _ i.property
    let L := Rooted.ofTree (ht _ i.property) r
    refine ⟨L, fun v => ?_, ?_⟩
    · change (T i.val).dist v r ≤ H
      rw [dist_comm]; exact hh v
    calc
      _ ≤ 3 * H * (2 * L.far.card) := Nat.mul_le_mul_left _ L.core_bound
      _ = 6 * H * L.far.card := by ring
      _ ≤ _ := by rw [Rooted.far_card]; exact hr
  choose W hw using ex
  let top : Ix (m+1) := ⟨m+1,by omega,le_rfl⟩
  let up := fun i : Ix m => (⟨i.val,i.property.1,Nat.le_succ_of_le i.property.2⟩ : Ix (m+1))
  let R := fun i : Ix m => W (up i)
  let L := W top
  refine extend_hub hm hH R L le_rfl (hw top).1 ?_ hprev
  have hsum : ∑ i, 3 * H * (R i).core.card ≤ ∑ i : Ix m, (i.val-1) :=
    sum_le_sum fun i _ => (hw (up i)).2
  rw [← mul_sum] at hsum
  have h1 := (Nat.mul_le_mul_left 2 hsum).trans (sum_edges_le_square m)
  have ht' : 3 * H * L.core.card ≤ m := (hw top).2
  have h2 := Nat.mul_le_mul_left (2*m) ht'
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by omega)
  calc
    _ = 2 * (3 * H * ∑ i, (R i).core.card) + 2*m*(3*H*L.core.card) := by ring
    _ ≤ m^2 + 2*m*m := Nat.add_le_add h1 h2
    _ = 3*m^2 := by ring

end Hub

theorem erdos_743_bounded_height (H n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hH : 0 < H)
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Hub.BoundedHeight H (T k)) :
    IsPacking n (Set.Icc 2 n) T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · refine packing_iff.mpr ⟨fun i => Fin.castLEEmb i.property.2, ?_⟩
      intro i
      have hi := Set.mem_Icc.mp i.property
      omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    apply Hub.extend_height (by omega) hH ht hs
    exact ih m (by omega) (fun k hk => ht k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)
      (fun k hk => hs k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)

end Erdos743
