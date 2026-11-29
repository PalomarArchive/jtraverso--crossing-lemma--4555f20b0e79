/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.K5MinorFreeChoosability.Planar.Embedding

/-!
# Good drawings, combinatorially

A drawing of `G` is recorded by its crossings `X` and, for every dart `d` of `G`, the list
`cr d` of the crossings met along the edge of `d`, in order from `d.fst` to `d.snd`. Its
*planarization* is the graph on `V ⊕ X` obtained by replacing every crossing by a vertex: the
edge of `d` becomes the path `d.fst, cr d, d.snd`. A *good drawing* is one in which every
crossing lies on exactly two edges, which have no common endpoint, two edges cross at most
once, and the planarization is planar (in the sense of rotation systems of genus zero,
`LeanPool.K5MinorFreeChoosability.IsPlanar`).
-/

@[expose] public section

namespace CrossingLemma

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} (G : SimpleGraph V)

/-- The planarization path of the dart `d`: its tail, the crossings on its edge, its head. -/
def walkList {X : Type*} (cr : G.Dart → List X) (d : G.Dart) : List (V ⊕ X) :=
  Sum.inl d.fst :: ((cr d).map Sum.inr ++ [Sum.inl d.snd])

/-- The planarization: consecutive vertices of the paths `walkList G cr d` are adjacent. -/
def planarization {X : Type*} (cr : G.Dart → List X) : SimpleGraph (V ⊕ X) :=
  SimpleGraph.fromRel fun a b => ∃ d, [a, b] <:+: walkList G cr d

/-- A good drawing of `G` with crossing set `X`. -/
structure GoodDrawing (X : Type*) where
  /-- The crossings on the edge of `d`, in order from `d.fst` to `d.snd`. -/
  cr : G.Dart → List X
  cr_symm : ∀ d, cr d.symm = (cr d).reverse
  nodup : ∀ d, (cr d).Nodup
  /-- Every crossing lies on exactly two edges, which have no common endpoint. -/
  crossing : ∀ x, ∃ d₁ d₂ : G.Dart, x ∈ cr d₁ ∧ x ∈ cr d₂ ∧
    [d₁.fst, d₁.snd, d₂.fst, d₂.snd].Nodup ∧ ∀ d, x ∈ cr d → d.edge = d₁.edge ∨ d.edge = d₂.edge
  /-- Two edges cross at most once. -/
  crossOnce : ∀ d₁ d₂ : G.Dart, d₁.edge ≠ d₂.edge → ∀ x y, x ∈ cr d₁ → x ∈ cr d₂ →
    y ∈ cr d₁ → y ∈ cr d₂ → x = y
  planar : IsPlanar (planarization G cr)

end CrossingLemma
