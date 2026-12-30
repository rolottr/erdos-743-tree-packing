import Erdos743.TwoStage

/-! Transporting models along injections and aligning a new spider with a
rainbow matching of old pendant edges. -/
open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Spider

variable {ι V : Type}

variable {W : Type} {G : SimpleGraph V} (f : V ↪ W)

lemma map_pendant {u v : V} (h : Pendant G u v) : Pendant (G.map f) (f u) (f v) := by
  refine ⟨map_adj_apply.mpr h.1, ?_⟩
  intro w he
  obtain ⟨i, j, hij, hi, rfl⟩ := (map_adj _ _ _ _).mp he
  have hh := f.injective hi
  subst i
  exact congrArg f (h.2 _ hij)

noncomputable def Model.push (S : Model G) (f : V ↪ W) : Model (G.map f) where
  root := f S.root
  arms := S.arms.image (Prod.map f f)
  matching := by
    constructor
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact f.injective.ne (S.matching.ne _ ha)
    · intro e he g hg x he' hg'
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hg
      apply congrArg
      rcases he' with rfl|rfl
      · apply S.matching.uniq _ ha _ hb a.1 (.inl rfl)
        exact hg'.imp (fun h => f.injective h) (fun h => f.injective h)
      · apply S.matching.uniq _ ha _ hb a.2 (.inr rfl)
        exact hg'.imp (fun h => f.injective h) (fun h => f.injective h)
  off := by
    intro e he h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    exact S.off _ ha (h.imp (fun h => f.injective h) (fun h => f.injective h))
  outer := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    exact map_pendant f (S.outer _ ha)
  inner := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    exact map_adj_apply.mpr (S.inner _ ha)
  cover := by
    have lift : ∀ a b, Branch G S.root S.arms a b →
        Branch (G.map f) (f S.root) (S.arms.image (Prod.map f f)) (f a) (f b) := by
      intro a b h
      rcases h with he|⟨rfl,h⟩
      · exact .inl (mem_image.mpr ⟨_, he, rfl⟩)
      refine .inr ⟨rfl, ?_⟩
      rcases h with h|⟨w, hw⟩
      · exact .inl (map_pendant f h)
      · exact .inr ⟨f w, mem_image.mpr ⟨_, hw, rfl⟩⟩
    intro x y he
    obtain ⟨i, j, hij, rfl, rfl⟩ := (map_adj _ _ _ _).mp he
    exact (S.cover i j hij).imp (lift i j) (lift j i)

lemma Model.push_le (S : Model G) (f : V ↪ W) : (S.push f).arms.card ≤ S.arms.card :=
  card_image_le

variable {α : Type}

def ports (r : V) (p : α → V × V) : Option (α × Bool) → V
  | none => r
  | some (a, false) => (p a).1
  | some (a, true) => (p a).2

lemma ports_injective (r : V) (p : α → V × V) (hn : ∀ i, (p i).1 ≠ (p i).2)
    (hr : ∀ i, ¬Ends (p i) r)
    (hu : ∀ i j x, Ends (p i) x → Ends (p j) x → i = j) :
    Function.Injective (ports r p) := by
  have hp : ∀ i b, Ends (p i) (ports r p (some (i,b))) := by
    intro i b
    cases b
    · exact .inl rfl
    · exact .inr rfl
  intro u v h
  rcases u with _|⟨i,b⟩ <;> rcases v with _|⟨j,c⟩
  · rfl
  · change r = _ at h
    exact (hr j (h.symm ▸ hp j c)).elim
  · change _ = r at h
    exact (hr i (h ▸ hp i b)).elim
  · have hij := hu i j _ (hp i b) (h.symm ▸ hp j c)
    subst j
    cases b <;> cases c
    · rfl
    · exact (hn i h).elim
    · exact (hn i h.symm).elim
    · rfl

variable {m : ℕ} {F : SimpleGraph (Fin (m + 1))} {M : Finset (Pick ι (Fin m))}

lemma align_arms (S : Model F) (hr : Rainbow M) (hc : S.arms.card = M.card) :
    ∃ (g : Fin (m + 1) ↪ Fin (m + 1)) (σ : ↥S.arms ≃ ↥M),
      g S.root = Fin.last m ∧ ∀ a : ↥S.arms,
        g a.val.1 = (σ a).val.2.2.castSucc ∧ g a.val.2 = (σ a).val.2.1.castSucc := by
  let σ := S.arms.equivOfCardEq hc
  let p := fun a : ↥S.arms => a.val
  let q := fun a : ↥S.arms => ((σ a).val.2.2.castSucc, (σ a).val.2.1.castSucc)
  have hp : Function.Injective (ports S.root p) := by
    apply ports_injective
    · exact fun a => S.matching.ne _ a.property
    · exact fun a => S.off _ a.property
    · exact fun a b x h h' =>
        Subtype.ext (S.matching.uniq _ a.property _ b.property x h h')
  have hq : Function.Injective (ports (Fin.last m) q) := by
    apply ports_injective
    · exact fun a => (Fin.castSucc_injective _).ne (hr.ne _ (σ a).property).symm
    · intro a h
      rcases h with h|h <;> exact (Fin.castSucc_ne_last _ h.symm)
    · intro a b x ha hb
      apply σ.injective
      apply Subtype.ext
      rcases ha with rfl|rfl
      · apply hr.vertex _ (σ a).property _ (σ b).property (σ a).val.2.2 (.inr rfl)
        exact hb.symm.imp (fun h => Fin.castSucc_injective _ h) (fun h => Fin.castSucc_injective _ h)
      · apply hr.vertex _ (σ a).property _ (σ b).property (σ a).val.2.1 (.inl rfl)
        exact hb.symm.imp (fun h => Fin.castSucc_injective _ h) (fun h => Fin.castSucc_injective _ h)
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair _ _ hp hq
  exact ⟨g.toEmbedding, σ, hg none, fun a => ⟨hg (some (a,false)), hg (some (a,true))⟩⟩

end Spider

end Erdos743
