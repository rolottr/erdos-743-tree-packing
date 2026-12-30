import Erdos743.Prune
import Erdos743.Rooted

/-! Embed the off-root forest and complete the assignment to a permutation. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Hub

open Spider

variable {V : Type}

variable {k m b H : ℕ} {G : SimpleGraph (Fin k)} (R : Rooted G)
variable [Fintype V] (A : V → V → Prop)

lemma embed (hb : R.core.card ≤ b) (hh : ∀ v, R.depth v ≤ H)
    (hs : (prune A b H univ).Nonempty) (S : Finset (Fin k))
    (hsub : S ⊆ R.core) (hpar : ∀ v ∈ S, v ∈ R.far → R.par v ∈ S) :
    ∃ g : Fin k → V, Set.InjOn g ↑S ∧
      (∀ v ∈ S, g v ∈ prune A b (H - R.depth v) univ) ∧
      (∀ v ∈ S, v ∈ R.far → A (g (R.par v)) (g v)) := by
  obtain ⟨z,hz⟩ := hs
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S = ∅
    · exact ⟨fun _ => z, by simp [h], by simp [h], by simp [h]⟩
    obtain ⟨v,hv,hd⟩ := S.exists_max_image R.depth (nonempty_iff_ne_empty.mpr h)
    let T := S.erase v
    have step : ∀ w ∈ S, R.depth (R.par w) + 1 = R.depth w :=
      fun w hw => (R.down w (R.core_ne (hsub hw))).2
    have smaller : ∀ w ∈ S, v ≠ R.par w := by
      intro w hw he
      have hh := hd w hw
      have hh' := step w hw
      rw [← he] at hh'
      omega
    have parent : ∀ w ∈ S, w ∈ R.far → R.par w ∈ T := fun w hw h =>
      mem_erase.mpr ⟨(smaller w hw).symm,hpar w hw h⟩
    obtain ⟨g,hi,hg,ha⟩ := ih T (erase_ssubset hv) ((erase_subset _ _).trans hsub)
      (fun w hw => parent w (mem_of_mem_erase hw))
    let P := prune A b (H - R.depth v) univ
    obtain ⟨F, hF, hsize, hadj⟩ : ∃ F ⊆ P, b ≤ F.card ∧
        ∀ x ∈ F, v ∈ R.far → A (g (R.par v)) x := by
      have hH := hh v
      by_cases hfar : v ∈ R.far
      · have he : H - R.depth (R.par v) = H - R.depth v + 1 := by
          have := step v hv
          omega
        have hp := hg _ (parent v hv hfar)
        rw [he,prune] at hp
        exact ⟨P.filter (A (g (R.par v))), filter_subset _ _, (mem_filter.mp hp).2,
          fun x hx _ => (mem_filter.mp hx).2⟩
      · have he : G.Adj R.root v := by
          by_contra hn
          exact hfar ((R.far_iff v).mpr ⟨R.core_ne (hsub hv),hn⟩)
        have hv1 : R.depth v = 1 := dist_eq_one_iff_adj.mpr he.symm
        have heq : H = H - R.depth v + 1 := by omega
        have hx := hz
        rw [heq,prune] at hx
        exact ⟨P.filter (A z), filter_subset _ _, (mem_filter.mp hx).2,
          fun _ _ h => (hfar h).elim⟩
    have ht : (T.image g).card < F.card := by
      have h1 := card_image_le (s := T) (f := g)
      have h2 : T.card < S.card := card_lt_card (erase_ssubset hv)
      have h3 := card_le_card hsub
      omega
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card ht
    let f := Function.update g v x
    have fv : f v = x := Function.update_self _ _ _
    have ft : ∀ w ∈ T, f w = g w := fun w hw => Function.update_of_ne (mem_erase.mp hw).1 _ _
    have xt : ∀ w ∈ T, x ≠ g w :=
      fun w hw e => hx' (mem_image.mpr ⟨w,hw,e.symm⟩)
    have casesS : ∀ w ∈ S, w = v ∨ w ∈ T := fun w hw =>
      or_iff_not_imp_left.mpr fun h => mem_erase.mpr ⟨h,hw⟩
    refine ⟨f, ?_, ?_, ?_⟩
    · intro u hu w hw h
      rcases casesS u hu with rfl|hu
      · rw [fv] at h
        exact (casesS w hw).resolve_right (fun ht => xt w ht (h.trans (ft w ht))) |>.symm
      rcases casesS w hw with rfl|hw
      · rw [fv] at h
        exact (xt u hu (h.symm.trans (ft u hu))).elim
      exact hi hu hw ((ft u hu).symm.trans (h.trans (ft w hw)))
    · intro w hw
      rcases casesS w hw with rfl|ht
      · rw [fv]
        exact hF hx
      rw [ft w ht]
      exact hg _ ht
    · intro w hw hfar
      rw [ft _ (parent w hw hfar)]
      rcases casesS w hw with rfl|ht
      · rw [fv]
        exact hadj x hx hfar
      rw [ft w ht]
      exact ha w ht hfar

variable {F : SimpleGraph (Fin (m+1))}

lemma align (L : Rooted F) (g : Fin (m+1) → Fin m) (hi : Set.InjOn g ↑L.core) :
    ∃ f : Fin (m+1) ↪ Fin (m+1), f L.root = Fin.last m ∧
      ∀ v ∈ L.core, f v = (g v).castSucc := by
  let S := insert L.root L.core
  let p := fun x : ↥S => x.val
  let q := fun x : ↥S => if x.val = L.root then Fin.last m else (g x.val).castSucc
  have hi' : Function.Injective q := by
    intro x y he
    apply Subtype.ext
    dsimp [q] at he
    split_ifs at he with hx hy hy
    · exact hx.trans hy.symm
    · exact ((g y.val).castSucc_ne_last he.symm).elim
    · exact ((g x.val).castSucc_ne_last he).elim
    · exact hi ((mem_insert.mp x.property).resolve_left hx)
        ((mem_insert.mp y.property).resolve_left hy) (Fin.castSucc_injective _ he)
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair p q Subtype.val_injective hi'
  refine ⟨f.toEmbedding, ?_, ?_⟩
  · simpa [p,q] using hf ⟨L.root, mem_insert_self _ _⟩
  intro v hv
  simpa [p,q,L.core_ne hv] using hf ⟨v, mem_insert_of_mem hv⟩

end Hub

end Erdos743
