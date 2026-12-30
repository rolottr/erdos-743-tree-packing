import Erdos743.Residual

/-! Simultaneous pruning in a dense orientation. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Hub

open Spider

variable {V : Type}

variable (A : V → V → Prop) (b : ℕ)

noncomputable def advance (S : Finset V) :=
  S.filter (fun x => b ≤ (S.filter (A x)).card)

noncomputable def prune : ℕ → Finset V → Finset V
  | 0, S => S
  | n+1, S => advance A b (prune n S)

lemma prune_shift (S : Finset V) (n : ℕ) :
    prune A b (n+1) S = prune A b n (advance A b S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prune, ih, prune]

def Covers (S : Finset V) (E : Finset (V × V)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x,y) ∈ E ∨ A x y ∨ A y x

lemma sparse (hb : 0 < b) (R : Finset V) (E : Finset (V × V))
    (hc : Covers A R E) (hd : ∀ x ∈ R, (R.filter (A x)).card < b) :
    R.card ^ 2 + R.card ≤ E.card + 2 * R.card * b := by
  let L := fun x => (R.filter (A x)).image (fun y => (x,y))
  let D := R.biUnion L
  have hs : R ×ˢ R ⊆ R.diag ∪ E ∪ both D := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    by_cases h : x = y
    · subst y
      exact mem_union_left _ (mem_union_left _ (by simpa using hx))
    rcases hc x hx y hy h with h|h|h
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ (mem_both.mpr (.inl
        (mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩,rfl⟩⟩)))
    · exact mem_union_right _ (mem_both.mpr (.inr
        (mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩⟩)))
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_product] at ht
  have hdg := card_union_le R.diag E
  rw [show R.diag.card = R.card by simp [Finset.diag]] at hdg
  have hD : D.card ≤ ∑ _x ∈ R, (b-1) := by
    apply card_biUnion_le.trans
    exact sum_le_sum fun x hx => card_image_le.trans (Nat.le_sub_one_of_lt (hd x hx))
  rw [sum_const, smul_eq_mul, Nat.mul_sub, mul_one] at hD
  have := both_le D
  have := Nat.mul_le_mul_left R.card hb
  rw [sq, mul_assoc]
  omega

private lemma scale (m a h q : ℕ) (ha : a^2 + a ≤ q) :
    2*m*h*a + h^2*a ≤ m^2 + h^2*q := by
  have hh : 2*m*h*a ≤ m^2 + h^2*a^2 := by
    have e : 2*(m:ℤ)*h*a ≤ (m:ℤ)^2 + (h:ℤ)^2*(a:ℤ)^2 := by
      nlinarith [sq_nonneg ((m:ℤ) - h*a)]
    exact_mod_cast e
  have he := Nat.mul_le_mul_left (h^2) ha
  rw [mul_add] at he
  omega

lemma exhausted (hb : 0 < b) (m H n : ℕ) (S : Finset V) (E : Finset (V × V))
    (hc : Covers A S E) (h : prune A b n S = ∅) :
    2*m*H*S.card + H^2*S.card ≤ n*m^2 + H^2*(E.card + 2*S.card*b) := by
  induction n generalizing S E with
  | zero =>
    change S = ∅ at h
    simp [h]
  | succ n ih =>
    let T := advance A b S
    let R := S \ T
    let P := fun e : V × V => e.1 ∈ R
    have hsub : T ⊆ S := filter_subset _ _
    have hd : ∀ x ∈ R, (R.filter (A x)).card < b := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      have hh : (S.filter (A x)).card < b :=
        lt_of_not_ge (fun h => hx' (mem_filter.mpr ⟨hx,h⟩))
      exact lt_of_le_of_lt (card_le_card (filter_subset_filter _ sdiff_subset)) hh
    have hR : Covers A R (E.filter P) := by
      intro x hx y hy hxy
      exact (hc x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy).imp_left
        (fun h => mem_filter.mpr ⟨h,hx⟩)
    have hT : Covers A T (E.filter (fun e => ¬P e)) := by
      intro x hx y hy hxy
      exact (hc x (hsub hx) y (hsub hy) hxy).imp_left
        (fun h => mem_filter.mpr ⟨h,fun hp => (mem_sdiff.mp hp).2 hx⟩)
    rw [prune_shift] at h
    have a := scale m R.card H _ (sparse A b hb R _ hR hd)
    have c := ih T _ hT h
    have hf := card_filter_add_card_filter_not (s := E) P
    have hk : R.card + T.card = S.card := card_sdiff_add_card_eq_card hsub
    rw [← hk, ← hf, Nat.succ_mul]
    convert Nat.add_le_add a c using 1 <;> ring

lemma survivor [Fintype V] {H : ℕ} (hm : 0 < Fintype.card V) (hH : 0 < H)
    (E : Finset (V × V)) (hc : Covers A univ E)
    (hr : H * (E.card + 2 * Fintype.card V * b) ≤ (Fintype.card V)^2) :
    (prune A b H univ).Nonempty := by
  by_cases hb : b = 0
  · have eq : ∀ n : ℕ, prune A b n univ = univ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [prune, ih]; simp [advance, hb]
    rw [eq]
    exact card_pos.mp (by simpa)
  by_contra hn
  have he := exhausted A b (by omega) (Fintype.card V) H H _ E hc
    (not_nonempty_iff_eq_empty.mp hn)
  rw [card_univ] at he
  have hm' := Nat.mul_le_mul_left H hr
  rw [← mul_assoc, ← sq] at hm'
  have eq : 2 * Fintype.card V * H * Fintype.card V = 2 * (H * (Fintype.card V)^2) := by ring
  rw [eq] at he
  have : 0 < H^2 * Fintype.card V := by positivity
  omega

end Hub

end Erdos743
