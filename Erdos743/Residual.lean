import Erdos743.Rainbow

/-! Rainbow matching in the residual graph. Tight counting uses spare outer
edges in colors that occur at least twice among the uncovered vertices. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Spider

variable {ι V : Type}

noncomputable def both (A : Finset (V × V)) := A ∪ A.image Prod.swap

lemma mem_both {A : Finset (V × V)} {x y : V} :
    (x, y) ∈ both A ↔ (x, y) ∈ A ∨ (y, x) ∈ A := by
  simp [both, Prod.ext_iff]

lemma both_le (A : Finset (V × V)) : (both A).card ≤ 2 * A.card := by
  exact (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)

lemma both_unique {A : Finset (V × V)} (ha : Matching A) {x y z : V}
    (hxy : (x,y) ∈ both A) (hzy : (z,y) ∈ both A) : x = z := by
  rcases mem_both.mp hxy with e|e <;> rcases mem_both.mp hzy with f|f
  · exact congrArg Prod.fst (ha.uniq _ e _ f y (.inr rfl) (.inr rfl))
  · have hh := ha.uniq _ e _ f y (.inr rfl) (.inl rfl)
    exact (ha.ne _ e (congrArg Prod.fst hh)).elim
  · have hh := ha.uniq _ e _ f y (.inl rfl) (.inr rfl)
    exact (ha.ne _ e (congrArg Prod.snd hh).symm).elim
  · exact congrArg Prod.snd (ha.uniq _ e _ f y (.inl rfl) (.inl rfl))

noncomputable def inside (A : Finset (V × V)) (R : Finset V) :=
  A.filter fun e => e.1 ∈ R ∧ e.2 ∈ R

noncomputable def busy (A : ι → Finset (V × V)) (M : Finset (Pick ι V)) (R : Finset V) :=
  M.filter fun e => 1 < (inside (A e.1) R).card

lemma spare {A : Finset (V × V)} {R : Finset V} (ha : Matching A)
    (hh : 1 < (inside A R).card) (x : V) :
    ∃ b ∈ A, b.1 ∈ R ∧ b.2 ∈ R ∧ ¬Ends b x := by
  by_contra hn
  have hall : ∀ b ∈ inside A R, Ends b x := by
    intro b hb
    obtain ⟨hb', h1, h2⟩ := mem_filter.mp hb
    exact of_not_not fun h => hn ⟨b, hb', h1, h2, h⟩
  apply not_le.mpr hh
  exact card_le_one.mpr fun b hb c hc =>
    ha.uniq _ (mem_filter.mp hb).1 _ (mem_filter.mp hc).1 x (hall _ hb) (hall _ hc)

variable {A : ι → Finset (V × V)} {M : Finset (Pick ι V)} {R : Finset V}

lemma on_selected (ha : ∀ i, Matching (A i))
    (hm : Best (fun e => e.2 ∈ A e.1) M)
    (hr : ∀ x ∈ R, x ∉ sites M)
    {i : ι} {e : V × V} (he : e ∈ A i) {x y : V}
    (hends : ∀ u, Ends e u → u = x ∨ u = y)
    (hx : x ∈ R) (hy : y ∈ R ∪ sites (busy A M R)) : Uses M i := by
  by_contra hc
  have hn := (ha i).ne e he
  rcases mem_union.mp hy with hy|hy
  · apply hm.blocks (e := (i, e)) he hn hc
    intro u hu
    rcases hends u hu with rfl|rfl
    · exact hr _ hx
    · exact hr _ hy
  obtain ⟨a, hat, hay⟩ := site_iff.mp hy
  obtain ⟨ham, hat'⟩ := mem_filter.mp hat
  obtain ⟨b, hb, h1, h2, hxb⟩ := spare (ha a.1) hat' x
  have hout : ∀ u, Ends b u → u ∉ sites M := by
    intro u hu
    rcases hu with rfl|rfl
    · exact hr _ h1
    · exact hr _ h2
  apply hm.blocks_swap (a := a) (b := (a.1,b)) (e := (i,e))
    ham hb ((ha _).ne _ hb) rfl hout he hn hc
  · intro u hu hm'
    rcases hends u hu with rfl|rfl
    · exact (hr _ hx hm').elim
    · exact hay
  · intro u hu hu'
    rcases hends u hu with rfl|rfl
    · exact hxb hu'
    · exact hout _ hu' (in_site ham hay)

noncomputable def contribution (A : Finset (V × V)) (R U : Finset V) :=
  both A ∩ (R ×ˢ (R ∪ U))

lemma light_bound {L : Finset (V × V)} (hL : Matching L) (U : Finset V)
    (hl : (inside L R).card ≤ 1) : (contribution L R U).card ≤ 2 + U.card := by
  let C := (both L).filter fun e => e.2 ∈ U
  have hC : C.card ≤ U.card := by
    refine card_le_card_of_injOn Prod.snd (fun e he => (mem_filter.mp he).2) ?_
    rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw (he : y = w)
    subst w
    exact Prod.ext (both_unique hL (mem_filter.mp hxy).1 (mem_filter.mp hzw).1) rfl
  have hs : contribution L R U ⊆ both (inside L R) ∪ C := by
    rintro ⟨x,y⟩ h
    obtain ⟨he,hp⟩ := mem_inter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    rcases mem_union.mp hy with hy|hy
    · apply mem_union_left
      rw [mem_both] at he ⊢
      exact he.imp (fun h => mem_filter.mpr ⟨h, hx, hy⟩)
        (fun h => mem_filter.mpr ⟨h, hy, hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he, hy⟩)
  have := both_le (inside L R)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

lemma sum_contributions (ha : ∀ i, Matching (A i)) (m : ℕ)
    (hsize : ∀ i, 4 * (A i).card ≤ m) :
    2 * (∑ e ∈ M, (contribution (A e.1) R (sites (busy A M R))).card) ≤
      (busy A M R).card * m + 2 * M.card * (2 + (sites (busy A M R)).card) := by
  let H := busy A M R
  let U := sites H
  have hle : ∀ e ∈ M, 2 * (contribution (A e.1) R U).card ≤
      (if e ∈ H then m else 0) + 2 * (2 + U.card) := by
    intro e he
    split_ifs with hh
    · have h : (both (A e.1) ∩ (R ×ˢ (R ∪ U))).card ≤ 2 * (A e.1).card :=
        (card_le_card inter_subset_left).trans (both_le _)
      change 2 * (both (A e.1) ∩ (R ×ˢ (R ∪ U))).card ≤ _
      have := hsize e.1
      omega
    · have hl : (inside (A e.1) R).card ≤ 1 := le_of_not_gt fun h =>
        hh (mem_filter.mpr ⟨he,h⟩)
      have := light_bound (ha e.1) U hl
      omega
  have hb := sum_le_sum hle
  have heq : M.filter (fun e => e ∈ H) = H := by
    ext e
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [← mul_sum, sum_add_distrib, ← sum_filter, heq, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at hb
  change _ ≤ H.card * m + 2 * M.card * (2 + U.card)
  rw [show 2 * M.card * (2 + U.card) = M.card * (2 * (2 + U.card)) by ring]
  exact hb

lemma residual_bound (ha : ∀ i, Matching (A i))
    (hm : Best (fun e => e.2 ∈ A e.1) M)
    (hr : ∀ x ∈ R, x ∉ sites M) (B : Finset (V × V))
    (hcov : ∀ x ∈ R, ∀ y ∈ R ∪ sites (busy A M R), x ≠ y →
      (x,y) ∈ both B ∨ ∃ i, (x,y) ∈ both (A i))
    (m : ℕ) (hsize : ∀ i, 4 * (A i).card ≤ m) :
    2 * (R.card * (R.card + 2 * (busy A M R).card)) ≤
      2 * R.card + 4 * B.card + (busy A M R).card * m +
        2 * M.card * (2 + 2 * (busy A M R).card) := by
  let H := busy A M R
  let U := sites H
  let E := fun e : Pick ι V => contribution (A e.1) R U
  have hh : H ⊆ M := filter_subset _ _
  have hu : U.card = 2 * H.card := (hm.toRainbow.sub hh).size
  have hd : Disjoint R U := Finset.disjoint_left.mpr fun x hx hx' =>
    hr _ hx (sites_mono hh hx')
  have hs : R ×ˢ (R ∪ U) ⊆ (R.diag ∪ both B) ∪ M.biUnion E := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    by_cases hxy : x = y
    · subst y
      exact mem_union_left _ (mem_union_left _ (by simpa using hx))
    rcases hcov x hx y hy hxy with hb|⟨i, hi⟩
    · exact mem_union_left _ (mem_union_right _ hb)
    have huse : Uses M i := by
      rcases mem_both.mp hi with he|he
      · exact on_selected ha hm hr he (fun _ h => h) hx hy
      · exact on_selected ha hm hr he (fun _ h => Or.symm h) hx hy
    obtain ⟨e, he, hei⟩ := huse
    apply mem_union_right
    refine mem_biUnion.mpr ⟨e, he, mem_inter.mpr ⟨?_, h⟩⟩
    rwa [hei]
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_product, card_union_of_disjoint hd, hu] at hc
  have h0 := card_union_le R.diag (both B)
  rw [show R.diag.card = R.card by simp [Finset.diag]] at h0
  have h1 := both_le B
  have h2 : (M.biUnion E).card ≤ ∑ e ∈ M, (E e).card := card_biUnion_le
  have h3 := sum_contributions (M := M) (R := R) ha m hsize
  change 2 * (∑ e ∈ M, (E e).card) ≤ H.card * m + 2 * M.card * (2 + U.card) at h3
  rw [hu] at h3
  change 2 * (R.card * (R.card + 2 * H.card)) ≤ 2 * R.card + 4 * B.card + H.card * m +
    2 * M.card * (2 + 2 * H.card)
  omega

end Spider

end Erdos743
