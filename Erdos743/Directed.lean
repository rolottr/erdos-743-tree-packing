import Erdos743.Forest
import Erdos743.Main

/-! Move the tails of a directed forest in the old colors. A head can be
a tail elsewhere. Tails may repeat, while heads and colors cannot. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Hub

open Spider

variable {V : Type}

variable {ι : Type} {m : ℕ} {F : SimpleGraph (Fin (m+1))}
    {K : ι → SimpleGraph (Fin m)} {r : ι → Fin m} {L : Rooted F}

def Arc (K : ι → SimpleGraph (Fin m)) (r : ι → Fin m) (x y : Fin m) :=
  ∃ i, r i = y ∧ Pendant (K i) y x

structure Plan (K : ι → SimpleGraph (Fin m)) (r : ι → Fin m) (L : Rooted F) where
  g : Fin (m+1) → Fin m
  inj : Set.InjOn g ↑L.core
  row : ↥L.far → ι
  label : ∀ a, r (row a) = g a.val
  leaf : ∀ a, Pendant (K (row a)) (g a.val) (g (L.par a.val))

namespace Plan

variable (P : Plan K r L)

lemma distinct : Function.Injective P.row := by
  intro a b h
  apply Subtype.ext
  exact P.inj (L.both_core a.property).1 (L.both_core b.property).1
    ((P.label a).symm.trans ((congrArg r h).trans (P.label b)))

def Moves (i : ι) (u : Fin m) :=
  ∃ a : ↥L.far, P.row a = i ∧ P.g (L.par a.val) = u

noncomputable def lift (i : ι) : Fin m ↪ Fin (m+1) where
  toFun u := if P.Moves i u then Fin.last m else u.castSucc
  inj' := by
    intro u v h
    dsimp only at h
    split_ifs at h with hu hv hv
    · obtain ⟨a,ha,rfl⟩ := hu
      obtain ⟨b,hb,rfl⟩ := hv
      rw [P.distinct (hb.trans ha.symm)]
    · exact (v.castSucc_ne_last h.symm).elim
    · exact (u.castSucc_ne_last h).elim
    · exact Fin.castSucc_injective _ h

noncomputable def after (i : ι) := (K i).map (P.lift i)

lemma cast {i : ι} {u v : Fin m} (h : P.lift i u = v.castSucc) :
    u = v ∧ ¬P.Moves i u := by
  change (if P.Moves i u then Fin.last m else u.castSucc) = _ at h
  split_ifs at h with he
  · exact (v.castSucc_ne_last h.symm).elim
  · exact ⟨Fin.castSucc_injective _ h, he⟩

lemma old {i : ι} {u v : Fin m} (h : (P.after i).Adj u.castSucc v.castSucc) :
    (K i).Adj u v ∧ ¬P.Moves i v := by
  obtain ⟨a,b,he,ha,hb⟩ := (map_adj _ _ _ _).mp h
  obtain ⟨rfl,_⟩ := P.cast ha
  obtain ⟨rfl,hn⟩ := P.cast hb
  exact ⟨he,hn⟩

lemma fresh {i : ι} {v : Fin m} (h : (P.after i).Adj (Fin.last m) v.castSucc) :
    ∃ a : ↥L.far, P.row a = i ∧ v = P.g a.val := by
  obtain ⟨u,w,he,hu,hw⟩ := (map_adj _ _ _ _).mp h
  obtain ⟨rfl,_⟩ := P.cast hw
  change (if P.Moves i u then Fin.last m else u.castSucc) = _ at hu
  split_ifs at hu with ht
  · obtain ⟨a,rfl,rfl⟩ := ht
    exact ⟨a,rfl,(P.leaf a).2 _ he⟩
  · exact (u.castSucc_ne_last hu).elim

lemma preserve (hu : UniqueEdges K) : UniqueEdges P.after := by
  have hh : ∀ i j (u : Fin m), (P.after i).Adj (Fin.last m) u.castSucc →
      (P.after j).Adj (Fin.last m) u.castSucc → i = j := by
    intro i j u hi hj
    obtain ⟨a,rfl,ha⟩ := P.fresh hi
    obtain ⟨b,rfl,hb⟩ := P.fresh hj
    have e : a = b := Subtype.ext (P.inj (L.both_core a.property).1
      (L.both_core b.property).1 (ha.symm.trans hb))
    exact congrArg P.row e
  intro i j x y hi hj
  cases x using Fin.lastCases <;> cases y using Fin.lastCases
  · exact (hi.ne rfl).elim
  · exact hh _ _ _ hi hj
  · exact hh _ _ _ hi.symm hj.symm
  · exact hu i j _ _ (P.old hi).1 (P.old hj).1

lemma fit (hu : UniqueEdges K) :
    ∃ f : Fin (m+1) ↪ Fin (m+1), ∀ i u v,
      F.Adj u v → ¬(P.after i).Adj (f u) (f v) := by
  obtain ⟨f,fr,fc⟩ := align L P.g P.inj
  have root_free : ∀ i v, F.Adj L.root v → ¬(P.after i).Adj (f L.root) (f v) := by
    intro i v hv
    rw [fr]
    generalize he : f v = x
    cases x using Fin.lastCases with
    | last => exact fun hh => hh.ne rfl
    | cast u =>
      intro h
      obtain ⟨a,_,ha⟩ := P.fresh h
      subst u
      have e := f.injective (he.trans (fc _ (L.both_core a.property).1).symm)
      exact ((L.far_iff _).mp a.property).2 (e ▸ hv)
  have old_free : ∀ i v, v ≠ L.root → ¬(P.after i).Adj (f v) (f (L.par v)) := by
    intro i v hv
    by_cases h : F.Adj L.root v
    · rw [L.root_parent h]
      exact fun he => root_free i v h he.symm
    have hfar := (L.far_iff v).mpr ⟨hv,h⟩
    let a : ↥L.far := ⟨v,hfar⟩
    rw [fc v (L.both_core hfar).1, fc _ (L.both_core hfar).2]
    intro he
    obtain ⟨ho,hn⟩ := P.old he
    exact hn ⟨a,hu _ _ _ _ (P.leaf a).1 ho,rfl⟩
  refine ⟨f, ?_⟩
  intro i u v he
  rcases L.cover u v he with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact old_free _ _ h
  · exact fun h' => old_free _ _ h h'.symm

end Plan

lemma plan {b H : ℕ} (hm : 0 < m) (hH : 0 < H)
    (E : Finset (Fin m × Fin m)) (hc : Covers (Arc K r) univ E)
    (hr : H * (E.card + 2 * m * b) ≤ m^2)
    (hb : L.core.card ≤ b) (hh : ∀ v, L.depth v ≤ H) : Nonempty (Plan K r L) := by
  have hs := survivor (Arc K r) b (by simpa) hH E hc (by simpa)
  obtain ⟨g,hi,_,ha⟩ := embed L _ hb hh hs L.core Subset.rfl (fun w _ hw => (L.both_core hw).2)
  have ex : ∀ a : ↥L.far, ∃ i, r i = g a.val ∧
      Pendant (K i) (g a.val) (g (L.par a.val)) :=
    fun a => ha _ (L.both_core a.property).1 a.property
  choose row hl hp using ex
  exact ⟨⟨g,hi,row,hl,hp⟩⟩

end Hub

end Erdos743
