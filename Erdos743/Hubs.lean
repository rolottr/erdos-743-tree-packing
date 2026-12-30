import Erdos743.Directed
import Erdos743.Transport

/-!
# Tree packing with square-root degree defect

For every k, write d for k−1 minus the degree of a chosen vertex of T k.
Under 8d(d+1) ≤ k−1, the trees pack in every order. Their branches have
unrestricted shapes. The directed pruning criterion also applies to rows
that satisfy a collective bound on the total size of their off-root forests.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Hub

open Spider

variable {V : Type}

variable {m : ℕ} {T : (k : ℕ) → SimpleGraph (Fin k)}

lemma host_arcs (R : ∀ i : Ix m, Rooted (T i.val))
    (f : (i : Ix m) → Fin i.val ↪ Fin m)
    (hu : UniqueEdges (fun i => (T i.val).map (f i))) :
    ∃ E : Finset (Fin m × Fin m), E.card ≤ 2 * ∑ i, (R i).core.card ∧
      Covers (Arc (fun i => (T i.val).map (f i)) (fun i => f i (R i).root)) univ E := by
  let B := fun i : Ix m => (R i).core.image (fun v => (f i v, f i ((R i).par v)))
  let C := univ.biUnion B
  let A := Arc (fun i => (T i.val).map (f i)) (fun i => f i (R i).root)
  have ex : ∀ i : Ix m, ∀ v, v ≠ (R i).root →
      (f i v, f i ((R i).par v)) ∈ C ∨ A (f i v) (f i ((R i).par v)) := by
    intro i v hv
    by_cases h : v ∈ (R i).core
    · exact .inl (mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨v,h,rfl⟩⟩)
    have hleaf := (R i).direct hv h
    rw [(R i).root_parent hleaf.1]
    exact .inr ⟨i,rfl,map_pendant (f i) hleaf⟩
  refine ⟨both C, (both_le C).trans (Nat.mul_le_mul_left _
    (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))), ?_⟩
  intro x _ y _ hxy
  obtain ⟨i,hi⟩ := covers_complete (fun i => (R i).tree) f hu x y hxy
  obtain ⟨v,w,he,rfl,rfl⟩ := (map_adj _ _ _ _).mp hi
  rcases (R i).cover v w he with ⟨h,rfl⟩|⟨h,rfl⟩
  · rcases ex i v h with h|h
    · exact .inl (mem_both.mpr (.inl h))
    · exact .inr (.inl h)
  · rcases ex i w h with h|h
    · exact .inl (mem_both.mpr (.inr h))
    · exact .inr (.inr h)

/-- The only numerical hypotheses are the height of the last tree and
a joint budget for the sizes after discarding roots and direct leaves. -/
theorem extend_hub {b H : ℕ} (hm : 0 < m) (hH : 0 < H)
    (R : ∀ i : Ix m, Rooted (T i.val)) (L : Rooted (T (m+1)))
    (hb : L.core.card ≤ b) (hh : ∀ v, L.depth v ≤ H)
    (hr : H * (2 * ∑ i, (R i).core.card + 2 * m * b) ≤ m^2)
    (hprev : IsPacking m (Set.Icc 2 m) T) :
    IsPacking (m+1) (Set.Icc 2 (m+1)) T := by
  obtain ⟨f,hu⟩ := packing_iff.mp hprev
  obtain ⟨E,he,hc⟩ := host_arcs R f hu
  obtain ⟨P⟩ := plan hm hH E hc
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right he _)).trans hr) hb hh
  let f' := fun i : Ix m => (f i).trans (P.lift i)
  have heq : ∀ i, (T i.val).map (f' i) = P.after i :=
    fun i => (SimpleGraph.map_map (T i.val) (f i) (P.lift i)).symm
  obtain ⟨g,hg⟩ := P.fit hu
  apply append_packing f' g
  · intro i j x y hi hj
    exact P.preserve hu i j x y (by rwa [← heq]) (by rwa [← heq])
  · intro i u v he
    rw [heq]
    exact hg _ _ _ he

/-- Sufficient local degree condition. The root may be any qualifying vertex. -/
def HighDegree {k : ℕ} (G : SimpleGraph (Fin k)) : Prop :=
  ∃ r : Fin k, 8 * (k - 1 - G.degree r) * (k - 1 - G.degree r + 1) ≤ k - 1

lemma extend_high (hm : 0 < m)
    (ht : ∀ k ∈ Set.Icc 2 (m+1), (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 (m+1), HighDegree (T k))
    (hprev : IsPacking m (Set.Icc 2 m) T) :
    IsPacking (m+1) (Set.Icc 2 (m+1)) T := by
  have ex : ∀ i : Ix (m+1), ∃ L : Rooted (T i.val),
      8 * L.far.card * (L.far.card + 1) ≤ i.val - 1 := by
    intro i
    obtain ⟨r,hr⟩ := hs _ i.property
    refine ⟨Rooted.ofTree (ht _ i.property) r, ?_⟩
    rw [Rooted.far_card]
    exact hr
  choose W hw using ex
  let top : Ix (m+1) := ⟨m+1,by omega,le_rfl⟩
  let up := fun i : Ix m => (⟨i.val,i.property.1,Nat.le_succ_of_le i.property.2⟩ : Ix (m+1))
  let R := fun i : Ix m => W (up i)
  let L := W top
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (fun i => (W i).far.card)
    (show (univ : Finset (Ix (m+1))).Nonempty from ⟨top,mem_univ _⟩)
  let d := (W j).far.card
  have hmax : ∀ i, (W i).far.card ≤ d := fun i => hj i (mem_univ _)
  have hbound : 8*d*(d+1) ≤ m := (hw j).trans (by have := j.property.2; omega)
  have hb : ∀ i, (W i).core.card ≤ 2*d :=
    fun i => (W i).core_bound.trans (Nat.mul_le_mul_left _ (hmax i))
  refine extend_hub hm (show 0 < d+1 by omega) R L (hb top)
    (fun v => (L.height v).trans (Nat.succ_le_succ (hmax top))) ?_ hprev
  have hsum : ∑ i, (R i).core.card ≤ m*(2*d) := by
    have e : ∑ i, (R i).core.card ≤ ∑ _i : Ix m, 2*d :=
      sum_le_sum (fun i _ => hb (up i))
    rw [sum_const,card_univ,ix_card,smul_eq_mul] at e
    exact e.trans (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ (d+1) * (2 * (m * (2*d)) + 2*m*(2*d)) := by gcongr
    _ = m * (8*d*(d+1)) := by ring
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ hbound

end Hub

theorem erdos_743_high_degree (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Hub.HighDegree (T k)) :
    IsPacking n (Set.Icc 2 n) T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · refine packing_iff.mpr ⟨fun i => Fin.castLEEmb i.property.2, ?_⟩
      intro i
      have hi := Set.mem_Icc.mp i.property
      omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    apply Hub.extend_high (by omega) ht hs
    exact ih m (by omega) (fun k hk => ht k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)
      (fun k hk => hs k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)

end Erdos743
