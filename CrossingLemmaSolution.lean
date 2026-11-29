/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CrossingLemma.Main
public import CrossingLemma.Sanity

/-!
# Proofs of the statements in `CrossingLemmaChallenge.lean`

The planarity definitions (`LeanPool.K5MinorFreeChoosability.IsPlanar` and the hypermap counts)
come from the pinned dependency jtraverso/kuratowski (PALOMAR-2026-10-15-000018); the
definitions `walkList`, `planarization` and `GoodDrawing` are in `CrossingLemma/Defs.lean`.

* `CrossingLemma/PlanarBound.lean`: `|E| ≤ 3 |V|` for planar graphs;
* `CrossingLemma/Count.lean`: the planarization has at least `|E| + 2 |X|` edges, hence
  `|E| ≤ 3 |V| + |X|`;
* `CrossingLemma/Restrict.lean`: restriction of a good drawing to a vertex set (its
  planarization is a topological minor of the original one);
* `CrossingLemma/Main.lean`: the probabilistic averaging, as exact weighted sums;
* `CrossingLemma/Sanity.lean`: good drawings without crossings are exactly plane maps.
-/

@[expose] public section

namespace CrossingLemma

open LeanPool.K5MinorFreeChoosability Finset

variable {V : Type*} {G : SimpleGraph V}

/-- **`cr(G) ≥ e - 3 n`:** a good drawing of `G` with crossing set `X` has
`|E(G)| ≤ 3 |V(G)| + |X|`. -/
theorem card_edgeFinset_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {X : Type*}
    [Fintype X] [DecidableEq X] (D : GoodDrawing G X) :
    #G.edgeFinset ≤ 3 * Fintype.card V + Fintype.card X :=
  card_edgeFinset_le_aux D

/-- **The crossing lemma** (Ajtai–Chvátal–Newborn–Szemerédi 1982, Leighton 1983): if
`|E(G)| ≥ 4 |V(G)|`, a good drawing of `G` with crossing set `X` has
`|E(G)|³ ≤ 64 |V(G)|² |X|`. -/
theorem crossing_lemma [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {X : Type*} [Fintype X]
    [DecidableEq X] (D : GoodDrawing G X) (h : 4 * Fintype.card V ≤ #G.edgeFinset) :
    #G.edgeFinset ^ 3 ≤ 64 * Fintype.card V ^ 2 * Fintype.card X :=
  crossing_lemma_aux D h

/-- Sanity check: `G` has a good drawing without crossings if and only if it is planar. -/
theorem isPlanar_iff_nonempty_goodDrawing [Finite V] :
    IsPlanar G ↔ Nonempty (GoodDrawing G Empty) :=
  isPlanar_iff_nonempty_goodDrawing_aux

end CrossingLemma
