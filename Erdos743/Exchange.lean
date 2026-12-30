import Erdos743.Selection

/-! Move the selected copies of y, and optionally one leaf z, to the new vertex. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Selection

variable {ι : Type} {m p : ℕ} {H : ι → SimpleGraph (Fin m)}
    (d : Selection H p) (sep : Prop)

def Moves (i : ι) (u : Fin m) : Prop :=
  (i ∈ d.s ∧ u = d.y) ∨ (sep ∧ i = d.c ∧ u = d.z)

lemma moves_unique {i : ι} {u v : Fin m} (hu : d.Moves sep i u)
    (hv : d.Moves sep i v) : u = v := by
  rcases hu with ⟨hi, rfl⟩|⟨_, rfl, rfl⟩ <;>
    rcases hv with ⟨hj, rfl⟩|⟨_, he, rfl⟩
  · rfl
  · exact (d.avoid (he ▸ hi)).elim
  · exact (d.avoid hj).elim
  · rfl

noncomputable def lift (i : ι) : Fin m ↪ Fin (m + 1) where
  toFun u := if d.Moves sep i u then Fin.last m else u.castSucc
  inj' := by
    intro u v he
    dsimp only at he
    split_ifs at he with hu hv hv
    · exact d.moves_unique sep hu hv
    · exact (v.castSucc_ne_last he.symm).elim
    · exact (u.castSucc_ne_last he).elim
    · exact Fin.castSucc_injective _ he

lemma lift_eq_cast {i : ι} {u v : Fin m} (h : d.lift sep i u = v.castSucc) :
    u = v ∧ ¬d.Moves sep i u := by
  change (if d.Moves sep i u then Fin.last m else u.castSucc) = _ at h
  split_ifs at h with hd
  · exact (v.castSucc_ne_last h.symm).elim
  · exact ⟨Fin.castSucc_injective _ h, hd⟩

lemma lift_eq_last {i : ι} {u : Fin m} (h : d.lift sep i u = Fin.last m) :
    d.Moves sep i u := by
  change (if d.Moves sep i u then Fin.last m else u.castSucc) = _ at h
  split_ifs at h with hd
  · exact hd
  · exact (u.castSucc_ne_last h).elim

noncomputable def raised (i : ι) : SimpleGraph (Fin (m + 1)) :=
  (H i).map (d.lift sep i)

lemma old_edge {i : ι} {u v : Fin m}
    (h : (d.raised sep i).Adj u.castSucc v.castSucc) :
    (H i).Adj u v ∧ ¬d.Moves sep i u ∧ ¬d.Moves sep i v := by
  obtain ⟨a, b, he, ha, hb⟩ := (map_adj _ _ _ _).mp h
  obtain ⟨rfl, hna⟩ := d.lift_eq_cast sep ha
  obtain ⟨rfl, hnb⟩ := d.lift_eq_cast sep hb
  exact ⟨he, hna, hnb⟩

lemma new_edge {i : ι} {v : Fin m}
    (h : (d.raised sep i).Adj (Fin.last m) v.castSucc) :
    (i ∈ d.s ∧ (H i).Adj d.y v) ∨ (sep ∧ i = d.c ∧ v = d.y) := by
  obtain ⟨a, b, he, ha, hb⟩ := (map_adj _ _ _ _).mp h
  obtain ⟨rfl, _⟩ := d.lift_eq_cast sep hb
  rcases d.lift_eq_last sep ha with ⟨hi, rfl⟩|⟨hs, rfl, rfl⟩
  · exact .inl ⟨hi, he⟩
  · exact .inr ⟨hs, rfl, d.leaf _ he⟩

lemma raised_unique (hu : UniqueEdges H) : UniqueEdges (d.raised sep) := by
  have fresh : ∀ i j (u : Fin m), (d.raised sep i).Adj (Fin.last m) u.castSucc →
      (d.raised sep j).Adj (Fin.last m) u.castSucc → i = j := by
    intro i j u hi hj
    rcases d.new_edge sep hi with ⟨_, he⟩|⟨_, rfl, h⟩ <;>
      rcases d.new_edge sep hj with ⟨_, he'⟩|⟨_, rfl, h'⟩
    · exact hu i j _ _ he he'
    · exact (he.ne h'.symm).elim
    · exact (he'.ne h.symm).elim
    · rfl
  intro i j x y hi hj
  cases x using Fin.lastCases <;> cases y using Fin.lastCases
  · exact (hi.ne rfl).elim
  · exact fresh _ _ _ hi hj
  · exact fresh _ _ _ hi.symm hj.symm
  · exact hu i j _ _ (d.old_edge sep hi).1 (d.old_edge sep hj).1

lemma free_small (hu : UniqueEdges H) {i : ι} {u : Fin m} (h : u ∈ d.P) :
    ¬(d.raised sep i).Adj d.y.castSucc u.castSucc := by
  intro he
  obtain ⟨ho, hy, _⟩ := d.old_edge sep he
  obtain ⟨j, hj, hj'⟩ := (d.mem u).mp h
  exact hy (.inl ⟨(hu _ _ _ _ hj' ho) ▸ hj, rfl⟩)

lemma free_connector (hu : UniqueEdges H) (hs : sep) {i : ι} :
    ¬(d.raised sep i).Adj d.y.castSucc d.z.castSucc := by
  intro he
  obtain ⟨ho, _, hz⟩ := d.old_edge sep he
  exact hz (.inr ⟨hs, hu _ _ _ _ ho d.edge, rfl⟩)

lemma free_large {i : ι} {u : Fin m} (hp : u ∉ d.P) (hy : sep → u ≠ d.y) :
    ¬(d.raised sep i).Adj (Fin.last m) u.castSucc := by
  intro he
  rcases d.new_edge sep he with ⟨hi, hi'⟩|⟨hs, _, h⟩
  · exact hp ((d.mem u).mpr ⟨i, hi, hi'⟩)
  · exact hy hs h

end Selection

end Erdos743
