import Erdos743.Basics

/-! A rainbow matching of directed leaf edges. The first coordinate is the
color, and the two vertices are the old parent and old leaf, in that order. -/

open SimpleGraph Finset
open scoped Classical

namespace Erdos743

namespace Spider

variable {ι V : Type}

abbrev Pick (ι V : Type) := ι × V × V

def Ends (e : V × V) (x : V) : Prop := x = e.1 ∨ x = e.2

structure Matching (A : Finset (V × V)) : Prop where
  ne : ∀ e ∈ A, e.1 ≠ e.2
  uniq : ∀ e ∈ A, ∀ f ∈ A, ∀ x, Ends e x → Ends f x → e = f

structure Rainbow (M : Finset (Pick ι V)) : Prop where
  ne : ∀ e ∈ M, e.2.1 ≠ e.2.2
  color : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f
  vertex : ∀ e ∈ M, ∀ f ∈ M, ∀ x, Ends e.2 x → Ends f.2 x → e = f

noncomputable def sites (M : Finset (Pick ι V)) : Finset V :=
  M.biUnion fun e => {e.2.1, e.2.2}

def Uses (M : Finset (Pick ι V)) (i : ι) : Prop := ∃ e ∈ M, e.1 = i

variable {M N : Finset (Pick ι V)} {e : Pick ι V} {x : V} {i : ι}

lemma site_iff : x ∈ sites M ↔ ∃ e ∈ M, Ends e.2 x := by
  simp [sites, Ends]

lemma in_site (he : e ∈ M) (hx : Ends e.2 x) : x ∈ sites M := site_iff.mpr ⟨e, he, hx⟩

lemma sites_mono (h : N ⊆ M) : sites N ⊆ sites M := by
  intro u hu
  obtain ⟨f, hf, he⟩ := site_iff.mp hu
  exact in_site (h hf) he

lemma sites_insert (e : Pick ι V) (M : Finset (Pick ι V)) (x : V) :
    x ∈ sites (insert e M) ↔ Ends e.2 x ∨ x ∈ sites M := by
  simp [sites, Ends, or_assoc]

lemma uses_insert (e : Pick ι V) (M : Finset (Pick ι V)) (i : ι) :
    Uses (insert e M) i ↔ e.1 = i ∨ Uses M i := by
  simp [Uses]

lemma Rainbow.size (h : Rainbow M) : (sites M).card = 2 * M.card := by
  have hd : (↑M : Set (Pick ι V)).PairwiseDisjoint (fun e => ({e.2.1, e.2.2} : Finset V)) := by
    intro e he f hf hne
    refine Finset.disjoint_left.mpr fun x hx hx' => hne (h.vertex _ he _ hf x ?_ ?_)
    · simpa [Ends] using hx
    · simpa [Ends] using hx'
  rw [sites, card_biUnion hd]
  trans ∑ _ ∈ M, (2 : ℕ)
  · exact sum_congr rfl fun e he => by simp [h.ne e he]
  · simp [Nat.mul_comm]

lemma Rainbow.sub (h : Rainbow M) (hs : N ⊆ M) : Rainbow N :=
  ⟨fun e he => h.ne e (hs he), fun e he f hf => h.color e (hs he) f (hs hf),
    fun e he f hf => h.vertex e (hs he) f (hs hf)⟩

lemma Rainbow.add (h : Rainbow M) (he : e.2.1 ≠ e.2.2)
    (hc : ¬Uses M e.1) (hv : ∀ x, Ends e.2 x → x ∉ sites M) :
    Rainbow (insert e M) := by
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · exact he
    · exact h.ne _ hf
  · intro f hf g hg heq
    rcases mem_insert.mp hf with rfl|hf₁ <;> rcases mem_insert.mp hg with rfl|hg₁
    · rfl
    · exact (hc ⟨g, hg₁, heq.symm⟩).elim
    · exact (hc ⟨f, hf₁, heq⟩).elim
    · exact h.color _ hf₁ _ hg₁ heq
  · intro f hf g hg x hx hx'
    rcases mem_insert.mp hf with rfl|hf₁ <;> rcases mem_insert.mp hg with rfl|hg₁
    · rfl
    · exact (hv x hx (in_site hg₁ hx')).elim
    · exact (hv x hx' (in_site hf₁ hx)).elim
    · exact h.vertex _ hf₁ _ hg₁ _ hx hx'

lemma Rainbow.combine (h : Rainbow M) (h' : Rainbow N)
    (hc : ∀ e ∈ N, ¬Uses M e.1) (hv : ∀ e ∈ N, ∀ x, Ends e.2 x → x ∉ sites M) :
    Rainbow (M ∪ N) ∧ (M ∪ N).card = M.card + N.card := by
  have hd : Disjoint M N := Finset.disjoint_left.mpr fun e he he' => hc _ he' ⟨e, he, rfl⟩
  refine ⟨?_, card_union_of_disjoint hd⟩
  constructor
  · intro f hf
    exact (mem_union.mp hf).elim (h.ne _) (h'.ne _)
  · intro f hf g hg heq
    rcases mem_union.mp hf with hf|hf <;> rcases mem_union.mp hg with hg|hg
    · exact h.color _ hf _ hg heq
    · exact (hc _ hg ⟨f, hf, heq⟩).elim
    · exact (hc _ hf ⟨g, hg, heq.symm⟩).elim
    · exact h'.color _ hf _ hg heq
  · intro f hf g hg x hx hx'
    rcases mem_union.mp hf with hf|hf <;> rcases mem_union.mp hg with hg|hg
    · exact h.vertex _ hf _ hg _ hx hx'
    · exact (hv _ hg x hx' (in_site hf hx)).elim
    · exact (hv _ hf x hx (in_site hg hx')).elim
    · exact h'.vertex _ hf _ hg _ hx hx'

structure Best (P : Pick ι V → Prop) (M : Finset (Pick ι V)) : Prop extends Rainbow M where
  ok : ∀ e ∈ M, P e
  bound : ∀ N : Finset (Pick ι V), Rainbow N → (∀ e ∈ N, P e) → N.card ≤ M.card

lemma exists_best [Fintype V] [Fintype ι] (P : Pick ι V → Prop) : ∃ M, Best P M := by
  let F : Finset (Finset (Pick ι V)) := univ.filter fun A => Rainbow A ∧ ∀ e ∈ A, P e
  have hn : F.Nonempty := by
    use ∅
    simp [F, show Rainbow (∅ : Finset (Pick ι V)) from ⟨by simp, by simp, by simp⟩]
  obtain ⟨A, hA, hm⟩ := F.exists_max_image Finset.card hn
  have h := (mem_filter.mp hA).2
  exact ⟨A, h.1, h.2, fun N hN hok => hm N (mem_filter.mpr ⟨mem_univ _, hN, hok⟩)⟩

variable {P : Pick ι V → Prop}

lemma Best.blocks (h : Best P M) (he : P e) (hne : e.2.1 ≠ e.2.2)
    (hc : ¬Uses M e.1) (hv : ∀ x, Ends e.2 x → x ∉ sites M) : False := by
  have hl := h.bound _ (h.toRainbow.add hne hc hv) (by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact he
    · exact h.ok _ ha)
  have hout : e ∉ M := fun he' => hc ⟨_, he', rfl⟩
  rw [card_insert_of_notMem hout] at hl
  omega

/-- Replace a chosen edge by a spare of its color disjoint from the proposed
edge. The proposal cannot now use a fresh color without violating maximality. -/
lemma Best.blocks_swap (h : Best P M) {a b : Pick ι V} (ha : a ∈ M)
    (hb : P b) (hbn : b.2.1 ≠ b.2.2) (hba : b.1 = a.1)
    (hbv : ∀ x, Ends b.2 x → x ∉ sites M)
    (he : P e) (hen : e.2.1 ≠ e.2.2) (hc : ¬Uses M e.1)
    (hev : ∀ x, Ends e.2 x → x ∈ sites M → Ends a.2 x)
    (heb : ∀ x, Ends e.2 x → ¬ Ends b.2 x) : False := by
  let S := M.erase a
  have hs : S ⊆ M := erase_subset _ _
  have hn : ¬Uses S b.1 := by
    rintro ⟨f, hf, hfb⟩
    exact (mem_erase.mp hf).1 (h.color _ (hs hf) _ ha (hfb.trans hba))
  have hr := (h.toRainbow.sub hs).add hbn hn (fun x hx hy => hbv x hx (sites_mono hs hy))
  have ho : b ∉ S := fun hmem => hn ⟨_, hmem, rfl⟩
  have hcard : (insert b S).card = M.card := by
    rw [card_insert_of_notMem ho]
    exact card_erase_add_one ha
  have h' : Best P (insert b S) := by
    refine ⟨hr, ?_, ?_⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact hb
      · exact h.ok _ (hs hf)
    · rw [hcard]
      exact h.bound
  apply h'.blocks he hen
  · intro hu
    rcases (uses_insert _ _ _).mp hu with hbe|⟨f,hf,hfe⟩
    · exact hc ⟨_, ha, hba.symm.trans hbe⟩
    · exact hc ⟨_, hs hf, hfe⟩
  · intro x hx hx'
    rcases (sites_insert _ _ _).mp hx' with hxb|hxs
    · exact heb x hx hxb
    obtain ⟨f, hf, hxf⟩ := site_iff.mp hxs
    exact (mem_erase.mp hf).1 (h.vertex _ (hs hf) _ ha x hxf
      (hev x hx (sites_mono hs hxs)))

end Spider

end Erdos743
