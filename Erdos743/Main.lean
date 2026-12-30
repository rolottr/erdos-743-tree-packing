import Erdos743.Exchange
import Erdos743.Shape

/-!
# Erdős 743 for trees with a vertex cover of size at most two

Every such family packs, in every order. The proof acts on the actual images of
a packing of the earlier trees, changing at most one vertex per earlier tree.
The statement for arbitrary trees is outside the conclusion.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

variable {m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

lemma append_packing (f : (i : Ix m) → Fin i.val ↪ Fin (m + 1))
    (g : Fin (m + 1) ↪ Fin (m + 1))
    (hu : UniqueEdges (fun i => (T i.val).map (f i)))
    (hg : ∀ (i : Ix m) u v, (T (m + 1)).Adj u v →
        ¬((T i.val).map (f i)).Adj (g u) (g v)) :
    IsPacking (m + 1) (Set.Icc 2 (m + 1)) T := by
  let H := fun i : Ix m => (T i.val).map (f i)
  let G := (T (m + 1)).map g
  have hn : ∀ i u v, G.Adj u v → ¬(H i).Adj u v := by
    intro i u v he
    obtain ⟨a, b, hab, rfl, rfl⟩ := (map_adj _ _ _ _).mp he
    exact hg i a b hab
  have slots : ∀ k ∈ Set.Icc 2 (m + 1), ∃ e : Fin k ↪ Fin (m + 1),
      (∃ i : Ix m, k = i.val ∧ (T k).map e = H i) ∨ (k = m + 1 ∧ (T k).map e = G) := by
    intro k hk
    by_cases h : k ≤ m
    · let i : Ix m := ⟨k, hk.1, h⟩
      exact ⟨f i, .inl ⟨i, rfl, rfl⟩⟩
    · have he : k = m + 1 := by have := hk.2; omega
      subst k
      exact ⟨g, .inr ⟨rfl, rfl⟩⟩
  choose F hF using fun i : Ix (m + 1) => slots i.val i.property
  refine packing_iff.mpr ⟨F, ?_⟩
  intro i j u v hi hj
  apply Subtype.ext
  change ((T i.val).map (F i)).Adj u v at hi
  change ((T j.val).map (F j)).Adj u v at hj
  rcases hF i with ⟨a, ha, ea⟩|⟨ha, ea⟩ <;> rw [ea] at hi <;>
    rcases hF j with ⟨b, hb, eb⟩|⟨hb, eb⟩ <;> rw [eb] at hj
  · exact ha.trans ((congrArg Subtype.val (hu a b u v hi hj)).trans hb.symm)
  · exact (hn a u v hj hi).elim
  · exact (hn b u v hi hj).elim
  · exact ha.trans hb.symm

lemma fit_last {ι : Type} {H : ι → SimpleGraph (Fin m)} (hu : UniqueEdges H)
    {G : SimpleGraph (Fin (m + 1))} (ht : G.IsTree) {a b : Fin (m + 1)}
    (hab : a ≠ b) (cover : ∀ u v, G.Adj u v → u = a ∨ u = b ∨ v = a ∨ v = b)
    (d : Selection H (leavesAt G a b).card) :
    ∃ (g : Fin (m + 1) ↪ Fin (m + 1)), ∀ (i : ι) u v, G.Adj u v →
      ¬(d.raised (∃ w, G.Adj a w ∧ G.Adj b w) i).Adj (g u) (g v) := by
  let sep := ∃ w, G.Adj a w ∧ G.Adj b w
  let Q := d.P.image Fin.castSucc
  have hQ : ∀ u : Fin m, u.castSucc ∈ Q ↔ u ∈ d.P := by
    intro u
    simp [Q]
  have hsize : (leavesAt G a b).card = Q.card := by
    rw [show Q.card = d.P.card from card_image_of_injective _ (Fin.castSucc_injective _)]
    exact d.size.symm
  obtain ⟨g, ga, gb, gA, gw⟩ := align ht hab (Fin.last m) d.y.castSucc d.z.castSucc
    d.y.castSucc_ne_last.symm d.z.castSucc_ne_last.symm
    ((Fin.castSucc_injective _).ne d.edge.ne) Q hsize
    (by simp [Q]) (fun h => d.not_y ((hQ _).mp h)) (fun h => d.not_z hu ((hQ _).mp h))
  have large : ∀ i u, G.Adj b u → ¬(d.raised sep i).Adj (g b) (g u) := by
    intro i u he
    rw [gb]
    have hnot : g u ∉ Q := fun h => (mem_leavesAt.mp ((gA _).mp h)).2.2 he
    have havoid : sep → g u ≠ d.y.castSucc := by
      rintro ⟨w, ha, hb⟩ heq
      have h := g.injective (heq.trans ga.symm)
      exact connector_not_adjacent ht hab ha hb (h ▸ he.symm)
    generalize h : g u = v at hnot havoid ⊢
    cases v using Fin.lastCases with
    | last => exact fun hh => hh.ne rfl
    | cast v =>
      apply d.free_large sep (fun h => hnot ((hQ _).mpr h))
      exact fun hs heq => havoid hs (congrArg Fin.castSucc heq)
  have small : ∀ i u, G.Adj a u → ¬(d.raised sep i).Adj (g a) (g u) := by
    intro i u he
    by_cases hub : u = b
    · subst u
      exact fun h => large i a he.symm h.symm
    rw [ga]
    by_cases hbu : G.Adj b u
    · rw [gw u he hbu]
      exact d.free_connector sep hu ⟨u, he, hbu⟩
    have ha := (gA u).mpr (mem_leavesAt.mpr ⟨he, hub, hbu⟩)
    obtain ⟨v, hv, heq⟩ := mem_image.mp ha
    rw [← heq]
    exact d.free_small sep hu hv
  refine ⟨g.toEmbedding, ?_⟩
  intro i u v he
  rcases cover u v he with rfl|rfl|rfl|rfl
  · exact small i v he
  · exact large i v he
  · exact fun h => small i u he.symm h.symm
  · exact fun h => large i u he.symm h.symm

/-- Add one two-cover tree to an earlier packing of two-cover trees. -/
theorem extend_two_cover (hm : 2 ≤ m)
    (ht : ∀ k ∈ Set.Icc 2 (m + 1), (T k).IsTree)
    (hc : ∀ k ∈ Set.Icc 2 (m + 1), TwoCover (T k))
    (hprev : IsPacking m (Set.Icc 2 m) T) :
    IsPacking (m + 1) (Set.Icc 2 (m + 1)) T := by
  obtain ⟨f, hf⟩ := packing_iff.mp hprev
  have hi : ∀ i : Ix m, i.val ∈ Set.Icc 2 (m + 1) :=
    fun i => ⟨i.property.1, Nat.le_succ_of_le i.property.2⟩
  have hl : m + 1 ∈ Set.Icc 2 (m + 1) := ⟨by omega, le_rfl⟩
  obtain ⟨a, b, hab, cover, hp⟩ := orient_cover (hc _ hl)
  rw [Fintype.card_fin] at hp
  obtain ⟨d⟩ := choose_selection (p := (leavesAt (T (m + 1)) a b).card)
    hm (fun i => ht _ (hi i)) (fun i => hc _ (hi i)) f hf (by omega)
  obtain ⟨g, hg⟩ := fit_last hf (ht _ hl) hab cover d
  let sep := ∃ w, (T (m + 1)).Adj a w ∧ (T (m + 1)).Adj b w
  let f' := fun i : Ix m => (f i).trans (d.lift sep i)
  have he : ∀ i, (T i.val).map (f' i) = d.raised sep i := by
    intro i
    exact (SimpleGraph.map_map (T i.val) (f i) (d.lift sep i)).symm
  apply append_packing f' g
  · intro i j u v hi hj
    exact d.raised_unique sep hf i j u v (by rwa [← he]) (by rwa [← he])
  · intro i u v huv
    rw [he]
    exact hg i u v huv

/-- All orders, including mixtures of stars, double stars and two hubs at
distance two with arbitrary numbers of private leaves. -/
theorem erdos_743_two_cover (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hc : ∀ k ∈ Set.Icc 2 n, TwoCover (T k)) :
    IsPacking n (Set.Icc 2 n) T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · refine packing_iff.mpr ⟨fun i => Fin.castLEEmb i.property.2, ?_⟩
      intro i j _ _ _ _
      apply Subtype.ext
      have hi := Set.mem_Icc.mp i.property
      have hj := Set.mem_Icc.mp j.property
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    apply extend_two_cover (by omega) ht hc
    exact ih m (by omega) (fun k hk => ht k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)
      (fun k hk => hc k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)

end Erdos743
