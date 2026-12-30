import Erdos743.Residual

/-! A direct pendant matching followed by one on the outer arm edges. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Spider

variable {ι V : Type}

def Pendant (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ u, G.Adj y u → u = x

def Branch (G : SimpleGraph V) (r : V) (L : Finset (V × V)) (x y : V) : Prop :=
  (x,y) ∈ L ∨ (x = r ∧ (Pendant G x y ∨ ∃ w, (y,w) ∈ L))

/-- Each ordered pair records the intermediate vertex and the tip of a
subdivided edge. All remaining branches are pendant edges at the root. -/
structure Model (G : SimpleGraph V) where
  root : V
  arms : Finset (V × V)
  matching : Matching arms
  off : ∀ e ∈ arms, ¬Ends e root
  outer : ∀ e ∈ arms, Pendant G e.1 e.2
  inner : ∀ e ∈ arms, G.Adj root e.1
  cover : ∀ x y, G.Adj x y → Branch G root arms x y ∨ Branch G root arms y x

lemma numeric_room {m r t b h k s : ℕ} (ht : t < s) (hs : 4 * s ≤ m)
    (hr : r + 2 * t = m) (hk : k ≤ t) (hb : 8 * b ≤ m * (m - 1))
    (hf : 2 * (r * (r + 2 * h)) ≤ 2 * r + 4 * b + h * m + 2 * k * (2 + 2 * h)) :
    False := by
  have hm : 1 ≤ m := by omega
  have hr' : m + 4 ≤ 2 * r := by omega
  have h1 : m * m ≤ (2 * r) * (2 * r - 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_sub, mul_one] at hb
  rw [Nat.mul_sub] at h1
  have h2 := Nat.mul_le_mul_left h (show m + 4 * k ≤ 4 * r by omega)
  have h3 : 8 * b ≤ m * m := hb.trans (Nat.sub_le _ _)
  have h4 : m * m + 2 * r * 4 ≤ 2 * r * (2 * r) := by
    have := Nat.mul_le_mul_left (2 * r) (show 4 ≤ 2 * r by omega)
    omega
  nlinarith [show 4 * k < r + r by omega, show 0 < r by omega]

variable {H : ι → SimpleGraph V} (S : ∀ i, Model (H i))

def Direct (e : Pick ι V) : Prop :=
  e.2.1 = (S e.1).root ∧ Pendant (H e.1) e.2.1 e.2.2

noncomputable def eligible (D : Finset (Pick ι V)) (i : ι) :=
  (S i).arms.filter fun e => ¬Uses D i ∧ ∀ x, Ends e x → x ∉ sites D

noncomputable def reserved (D : Finset (Pick ι V)) (i : ι) : Finset (V × V) :=
  if Uses D i then (S i).arms else
    (S i).arms.image (fun e => ((S i).root, e.1))

variable {D M : Finset (Pick ι V)}

lemma eligible_matching (D : Finset (Pick ι V)) (i : ι) : Matching (eligible S D i) :=
  ⟨fun _ he => (S i).matching.ne _ (mem_filter.mp he).1,
   fun _ he _ hf => (S i).matching.uniq _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1⟩

lemma reserved_le (D : Finset (Pick ι V)) (i : ι) :
    (reserved S D i).card ≤ (S i).arms.card := by
  unfold reserved
  split_ifs
  · exact le_rfl
  · exact card_image_le

lemma branch_in_residual (hd : Best (Direct S) D) {i : ι} {x y : V}
    (hx : x ∉ sites D) (hy : y ∉ sites D)
    (hb : Branch (H i) (S i).root (S i).arms x y) :
    (x,y) ∈ reserved S D i ∨ (x,y) ∈ eligible S D i := by
  have hfree : ∀ u, Ends (x,y) u → u ∉ sites D := by
    intro u hu
    rcases hu with (rfl|rfl)
    · exact hx
    · exact hy
  rcases hb with ha|⟨hr,ht⟩
  · by_cases hi : Uses D i
    · exact .inl (by simpa [reserved, hi] using ha)
    · exact .inr (mem_filter.mpr ⟨ha, hi, hfree⟩)
  have hno : ¬Uses D i := by
    rintro ⟨e, he, rfl⟩
    exact hx (in_site he (.inl (hr.trans (hd.ok _ he).1.symm)))
  rcases ht with he|⟨w, hw⟩
  · exact (hd.blocks (e := (i,x,y)) ⟨hr, he⟩ he.1.ne hno hfree).elim
  · left
    simp only [reserved, hno, ↓reduceIte]
    exact mem_image.mpr ⟨(y,w), hw, Prod.ext hr.symm rfl⟩

lemma eligible_info {i : ι} {e : V × V} (he : e ∈ eligible S D i) :
    e ∈ (S i).arms ∧ ¬Uses D i ∧ ∀ x, Ends e x → x ∉ sites D :=
  mem_filter.mp he

lemma eligible_le (D : Finset (Pick ι V)) (i : ι) :
    (eligible S D i).card ≤ (S i).arms.card := card_le_card (filter_subset _ _)

variable [Fintype ι] [Fintype V]

lemma two_stage (cov : ∀ x y : V, x ≠ y → ∃ i, (H i).Adj x y)
    (hsize : ∀ i, 4 * (S i).arms.card ≤ Fintype.card V)
    (hsum : 8 * ∑ i, (S i).arms.card ≤ Fintype.card V * (Fintype.card V - 1))
    (s : ℕ) (hs : 4 * s ≤ Fintype.card V) :
    ∃ T : Finset (Pick ι V), Rainbow T ∧ T.card = s ∧
      ∀ e ∈ T, Pendant (H e.1) e.2.1 e.2.2 := by
  obtain ⟨D,hd⟩ := exists_best (Direct S)
  let A := eligible S D
  obtain ⟨M,hm⟩ := exists_best (fun e : Pick ι V => e.2 ∈ A e.1)
  have propM : ∀ e ∈ M, e.2 ∈ (S e.1).arms ∧ ¬Uses D e.1 ∧
      ∀ x, Ends e.2 x → x ∉ sites D :=
    fun e he => eligible_info S (hm.ok _ he)
  obtain ⟨hall,hcount⟩ := hd.toRainbow.combine hm.toRainbow
    (fun e he => (propM _ he).2.1) (fun e he => (propM _ he).2.2)
  have hle : s ≤ (D ∪ M).card := by
    by_contra! hlt
    let R := (sites (D ∪ M))ᶜ
    let B := univ.biUnion (reserved S D)
    have hR : R.card + 2 * (D ∪ M).card = Fintype.card V := by
      rw [← hall.size]
      exact card_compl_add_card _
    have hr : ∀ x ∈ R, x ∉ sites M := fun _ hx hx' =>
      mem_compl.mp hx (sites_mono subset_union_right hx')
    have hB : 8 * B.card ≤ Fintype.card V * (Fintype.card V - 1) := by
      apply le_trans _ hsum
      exact Nat.mul_le_mul_left _ (card_biUnion_le.trans
        (sum_le_sum fun i _ => reserved_le S D i))
    have hA : ∀ i, 4 * (A i).card ≤ Fintype.card V := fun i =>
      (Nat.mul_le_mul_left 4 (eligible_le S D i)).trans (hsize i)
    apply numeric_room hlt hs hR (show M.card ≤ (D ∪ M).card by omega) hB
      (h := (busy A M R).card)
    refine residual_bound (eligible_matching S D) hm hr B ?_ _ hA
    intro x hx y hy hxy
    have free : ∀ u ∈ R ∪ sites (busy A M R), u ∉ sites D := by
      intro u hu
      rcases mem_union.mp hu with hu|hu
      · exact fun h => mem_compl.mp hu (sites_mono subset_union_left h)
      obtain ⟨e, he, he'⟩ := site_iff.mp hu
      exact (propM e (mem_filter.mp he).1).2.2 u he'
    have hxd := free x (mem_union_left _ hx)
    have hyd := free y hy
    obtain ⟨i, hi⟩ := cov x y hxy
    rcases (S i).cover _ _ hi with h|h
    · rcases branch_in_residual S hd hxd hyd (i := i) h with hb|ha
      · exact .inl (mem_both.mpr (.inl (mem_biUnion.mpr ⟨i, mem_univ _, hb⟩)))
      · exact .inr ⟨i, mem_both.mpr (.inl ha)⟩
    · rcases branch_in_residual S hd hyd hxd (i := i) h with hb|ha
      · exact .inl (mem_both.mpr (.inr (mem_biUnion.mpr ⟨i, mem_univ _, hb⟩)))
      · exact .inr ⟨i, mem_both.mpr (.inr ha)⟩
  obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq hle
  refine ⟨T, hall.sub ht, ht', ?_⟩
  intro e he
  rcases mem_union.mp (ht he) with h|h
  · exact (hd.ok e h).2
  · exact (S e.1).outer e.2 (propM e h).1

end Spider

end Erdos743
