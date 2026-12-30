import Erdos743

open SimpleGraph

-- Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
-- Unchanged definition from FormalConjectures/ErdosProblems/743.lean
-- at a11993e6a5e9e8082797b3cd6b69486e32320a1d, in a separate namespace.
namespace Reference

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

end Reference

open Erdos743

example : Erdos743.IsPacking = Reference.IsPacking := rfl

example (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hc : ∀ k ∈ Set.Icc 2 n, TwoCover (T k)) :
    Reference.IsPacking n (Set.Icc 2 n) T :=
  Erdos743.erdos_743_two_cover n T ht hc

example (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Spider.QuarterSpider (T k)) :
    Reference.IsPacking n (Set.Icc 2 n) T :=
  Erdos743.erdos_743_quarter_spiders n T ht hs

example (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Spider.ShortArms (T k)) :
    Reference.IsPacking n (Set.Icc 2 n) T :=
  Erdos743.erdos_743_two_spiders n T ht hs

example (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Hub.HighDegree (T k)) :
    Reference.IsPacking n (Set.Icc 2 n) T :=
  Erdos743.erdos_743_high_degree n T ht hs

example (H n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hH : 0 < H)
    (ht : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hs : ∀ k ∈ Set.Icc 2 n, Hub.BoundedHeight H (T k)) :
    Reference.IsPacking n (Set.Icc 2 n) T :=
  Erdos743.erdos_743_bounded_height H n T hH ht hs

#print axioms Erdos743.erdos_743_two_cover
#print axioms Erdos743.erdos_743_quarter_spiders
#print axioms Erdos743.erdos_743_two_spiders
#print axioms Erdos743.erdos_743_high_degree
#print axioms Erdos743.erdos_743_bounded_height
#print axioms Erdos743.extend_two_cover
#print axioms Erdos743.complete_sums
#print axioms Erdos743.Spider.extend_spider
#print axioms Erdos743.Spider.two_stage
#print axioms Erdos743.Spider.residual_bound
#print axioms Erdos743.Hub.extend_hub
#print axioms Erdos743.Hub.survivor
