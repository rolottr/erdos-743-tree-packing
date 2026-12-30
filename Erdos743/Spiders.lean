import Erdos743.Transport
import Erdos743.Main

/-!
# Tree packing for two-spiders at one quarter

A two-spider is a star with a number of distinct edges each subdivided once.
We allow up to one length-two arm per four edges. This strengthens the sufficient
coefficient (3 − √5)/4 of Gubanyi, "A special case of the tree packing conjecture".
See TwoStage for the exchange count and Residual for the switching argument.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Spider

variable {ι V : Type}

variable {m : ℕ} {H : ι → SimpleGraph (Fin m)} {M : Finset (Pick ι (Fin m))}

def Taken (M : Finset (Pick ι (Fin m))) (i : ι) (v : Fin m) :=
  ∃ u, (i,u,v) ∈ M

namespace Rainbow

variable (hr : Rainbow M)

noncomputable def move (hr : Rainbow M) (i : ι) : Fin m ↪ Fin (m + 1) where
  toFun v := if Taken M i v then Fin.last m else v.castSucc
  inj' := by
    intro u v h
    dsimp only at h
    split_ifs at h with hu hv hv
    · obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact congrArg (fun e => e.2.2) (hr.color _ ha _ hb rfl)
    · exact (v.castSucc_ne_last h.symm).elim
    · exact (u.castSucc_ne_last h).elim
    · exact Fin.castSucc_injective _ h

noncomputable def after (hr : Rainbow M) (H : ι → SimpleGraph (Fin m)) (i : ι) :=
  (H i).map (hr.move i)

lemma cast (hr : Rainbow M) {i : ι} {u v : Fin m} (h : hr.move i u = v.castSucc) :
    u = v ∧ ¬Taken M i u := by
  change (if Taken M i u then Fin.last m else u.castSucc) = _ at h
  split_ifs at h with he
  · exact (v.castSucc_ne_last h.symm).elim
  · exact ⟨Fin.castSucc_injective _ h, he⟩

lemma old (hr : Rainbow M) {i : ι} {u v : Fin m}
    (h : (hr.after H i).Adj u.castSucc v.castSucc) : (H i).Adj u v ∧ ¬Taken M i v := by
  obtain ⟨a, b, he, ha, hb⟩ := (map_adj _ _ _ _).mp h
  obtain ⟨rfl, _⟩ := hr.cast ha
  obtain ⟨rfl, hn⟩ := hr.cast hb
  exact ⟨he, hn⟩

lemma fresh (hr : Rainbow M) (hl : ∀ e ∈ M, Pendant (H e.1) e.2.1 e.2.2)
    {i : ι} {v : Fin m} (h : (hr.after H i).Adj (Fin.last m) v.castSucc) :
    ∃ b, (i,v,b) ∈ M := by
  obtain ⟨a, b, he, ha, hb⟩ := (map_adj _ _ _ _).mp h
  obtain ⟨rfl, _⟩ := hr.cast hb
  change (if Taken M i a then Fin.last m else a.castSucc) = _ at ha
  split_ifs at ha with ht
  · obtain ⟨u, hu⟩ := ht
    have hu' : b = u := (hl _ hu).2 _ he
    exact ⟨a, hu'.symm ▸ hu⟩
  · exact (a.castSucc_ne_last ha).elim

lemma preserve (hr : Rainbow M) (hl : ∀ e ∈ M, Pendant (H e.1) e.2.1 e.2.2)
    (hu : UniqueEdges H) : UniqueEdges (hr.after H) := by
  have hh : ∀ i j (u : Fin m), (hr.after H i).Adj (Fin.last m) u.castSucc →
      (hr.after H j).Adj (Fin.last m) u.castSucc → i = j := by
    intro i j u hi hj
    obtain ⟨v, hv⟩ := hr.fresh hl hi
    obtain ⟨w, hw⟩ := hr.fresh hl hj
    exact congrArg Prod.fst (hr.vertex _ hv _ hw u (.inl rfl) (.inl rfl))
  intro i j x y hi hj
  cases x using Fin.lastCases <;> cases y using Fin.lastCases
  · exact (hi.ne rfl).elim
  · exact hh _ _ _ hi hj
  · exact hh _ _ _ hi.symm hj.symm
  · exact hu i j _ _ (hr.old hi).1 (hr.old hj).1

lemma fit (hr : Rainbow M) (hl : ∀ e ∈ M, Pendant (H e.1) e.2.1 e.2.2)
    (hu : UniqueEdges H) {G : SimpleGraph (Fin (m + 1))} (S : Model G)
    (hc : S.arms.card = M.card) :
    ∃ g : Fin (m + 1) ↪ Fin (m + 1), ∀ i u v,
      G.Adj u v → ¬(hr.after H i).Adj (g u) (g v) := by
  obtain ⟨g,σ,gr,ga⟩ := align_arms S hr hc
  have root_free : ∀ i v, G.Adj S.root v → ¬(hr.after H i).Adj (g S.root) (g v) := by
    intro i v hv
    rw [gr]
    generalize he : g v = w
    cases w using Fin.lastCases with
    | last => exact fun hh => hh.ne rfl
    | cast u =>
      intro h
      obtain ⟨b,hb⟩ := hr.fresh hl h
      obtain ⟨a,ha⟩ := σ.surjective (⟨(i,u,b), hb⟩ : ↥M)
      have hg := (ga a).2
      rw [ha] at hg
      have ha' : v = a.val.2 := g.injective (he.trans hg.symm)
      rw [ha'] at hv
      exact S.off _ a.property (.inl ((S.outer _ a.property).2 _ hv.symm))
  have branch_free : ∀ i x y, G.Adj x y → Branch G S.root S.arms x y →
      ¬(hr.after H i).Adj (g x) (g y) := by
    intro i x y he hb
    rcases hb with ha|⟨rfl, _⟩
    · let a : ↥S.arms := ⟨(x,y), ha⟩
      obtain ⟨ha1,ha2⟩ := ga a
      change g x = _ at ha1
      change g y = _ at ha2
      rw [ha1,ha2]
      intro h
      obtain ⟨ho, hn⟩ := hr.old h.symm
      have hi := hu i (σ a).val.1 _ _ ho (hl _ (σ a).property).1
      subst i
      exact hn ⟨_,(σ a).property⟩
    · exact root_free i y he
  refine ⟨g, ?_⟩
  intro i x y he
  rcases S.cover x y he with hb|hb
  · exact branch_free i x y he hb
  · exact fun h => branch_free i y x he.symm hb h.symm

end Rainbow

/-- A star with at most (k−1)/4 distinct edges subdivided once, k the resulting order. -/
def QuarterSpider {k : ℕ} (G : SimpleGraph (Fin k)) : Prop :=
  ∃ S : Model G, 4 * S.arms.card ≤ k - 1

lemma total_budget {d : Ix m → ℕ} (hd : ∀ i, 4 * d i ≤ i.val - 1) :
    8 * ∑ i, d i ≤ m * (m - 1) := by
  have h := sum_le_sum (s := univ) (f := fun i => 4 * d i) (g := fun i : Ix m => i.val - 1)
    (fun i _ => hd i)
  rw [← mul_sum, ← sum_subtype (Icc 2 m) (p := fun i => i ∈ Set.Icc 2 m)
    (fun i => by simp) (fun i => i - 1)] at h
  have he : 2 * ∑ k ∈ Icc 2 m, (k - 1) = m * (m - 1) := by
    clear h hd d
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases h : m = 0
      · subst m
        simp
      rw [sum_Icc_succ_top (by omega), mul_add, ih, Nat.add_sub_cancel,
        Nat.mul_sub, mul_one]
      have h' : m ≤ m * m := by nlinarith
      nlinarith [Nat.sub_add_cancel h']
  omega

variable {T : (k : ℕ) → SimpleGraph (Fin k)}

lemma extend_spider (hm : 1 ≤ m)
    (ht : ∀ k ∈ Set.Icc 2 (m + 1), (T k).IsTree)
    (hc : ∀ k ∈ Set.Icc 2 (m + 1), QuarterSpider (T k))
    (hprev : IsPacking m (Set.Icc 2 m) T) :
    IsPacking (m + 1) (Set.Icc 2 (m + 1)) T := by
  obtain ⟨f,hf⟩ := packing_iff.mp hprev
  have hi : ∀ i : Ix m, i.val ∈ Set.Icc 2 (m + 1) :=
    fun i => ⟨i.property.1, Nat.le_succ_of_le i.property.2⟩
  have prev : ∀ i : Ix m, ∃ S : Model (T i.val), 4 * S.arms.card ≤ i.val - 1 :=
    fun i => hc _ (hi i)
  choose W hw using prev
  let S := fun i : Ix m => (W i).push (f i)
  have he : ∀ i, 4 * (S i).arms.card ≤ i.val - 1 := fun i =>
    (Nat.mul_le_mul_left _ ((W i).push_le (f i))).trans (hw i)
  have hsize : ∀ i, 4 * (S i).arms.card ≤ Fintype.card (Fin m) := by
    intro i
    rw [Fintype.card_fin]
    exact (he i).trans ((Nat.sub_le _ _).trans i.property.2)
  obtain ⟨L, hL⟩ := hc (m+1) ⟨by omega, le_rfl⟩
  obtain ⟨M,hr,hcard,hl⟩ := two_stage S (covers_complete (fun i => ht _ (hi i)) f hf)
    hsize (by rw [Fintype.card_fin]; exact total_budget he)
    L.arms.card (by rw [Fintype.card_fin]; omega)
  obtain ⟨g,hg⟩ := hr.fit hl hf L hcard.symm
  let f' := fun i : Ix m => (f i).trans (hr.move i)
  have eq : ∀ i, (T i.val).map (f' i) =
      hr.after (fun j => (T j.val).map (f j)) i := by
    intro i
    exact (SimpleGraph.map_map (T i.val) (f i) (hr.move i)).symm
  apply append_packing f' g
  · intro i j u v hi hj
    exact hr.preserve hl hf i j u v (by rwa [← eq]) (by rwa [← eq])
  · intro i u v h
    rw [eq]
    exact hg i u v h

end Spider

/-- Tree packing for arbitrary mixtures of two-spiders with up to a quarter
as many length-two arms as edges in each tree. -/
theorem erdos_743_quarter_spiders (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Spider.QuarterSpider (T k)) :
    IsPacking n (Set.Icc 2 n) T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · refine packing_iff.mpr ⟨fun i => Fin.castLEEmb i.property.2, ?_⟩
      intro i
      have hi := Set.mem_Icc.mp i.property
      omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    apply Spider.extend_spider (by omega) ht hs
    exact ih m (by omega) (fun k hk => ht k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)
      (fun k hk => hs k ⟨hk.1, Nat.le_succ_of_le hk.2⟩)

end Erdos743
