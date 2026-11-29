# The crossing lemma in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

**Theorem (crossing lemma; Ajtai–Chvátal–Newborn–Szemerédi 1982, Leighton 1983).** A good drawing
of a graph with `n` vertices and `e ≥ 4n` edges has at least `e³ / (64 n²)` crossings.

The audited statements are in [`CrossingLemmaChallenge.lean`](CrossingLemmaChallenge.lean),
which imports only Mathlib (namespace `CrossingLemma`):

| Lean name | Statement |
|---|---|
| `card_edgeFinset_le` | a good drawing with crossing set `X` has `e ≤ 3n + |X|`, i.e. `cr(G) ≥ e − 3n` |
| `crossing_lemma` | if `e ≥ 4n`, a good drawing with crossing set `X` has `e³ ≤ 64 n² |X|` |
| `isPlanar_iff_nonempty_goodDrawing` | sanity check: `G` has a good drawing without crossings iff `G` is planar |

## Definitions

* **Planarity.** A planar graph is one with a rotation system of genus zero (Euler defect `0`).
  This is the definition of the registered entries
  [planar-list-colouring](https://github.com/jtraverso/planar-list-colouring)
  (PALOMAR-2026-10-15-000005) and [kuratowski](https://github.com/jtraverso/kuratowski)
  (PALOMAR-2026-10-15-000018). It is copied verbatim into the Challenge, under the same names
  (`LeanPool.K5MinorFreeChoosability.IsPlanar`). The Heffter–Edmonds–Ringel rotation principle
  matches it with embeddings in the sphere; that correspondence is not formalized.
* **Good drawings** (`CrossingLemma.GoodDrawing G X`). A drawing is given by a crossing set `X`
  and, for every dart `d`, the list `cr d` of crossings along its edge, in order from tail to
  head. Its planarization (`planarization`) replaces each crossing by a vertex. A drawing is
  good when all of the following hold:
  - every crossing lies on exactly two edges;
  - those two edges have no common endpoint;
  - two edges cross at most once;
  - the planarization is planar.

  A drawing in the plane with the minimum number of crossings is good and gives such data. These
  topological facts are not formalized; the crossing number is taken over these combinatorial
  drawings.

## How the proof goes

1. **`PlanarBound.lean`**: a planar graph on `n` vertices has at most `3n` edges.
   - With minimum degree two this is Euler's formula plus the bound that every face has length at
     least three.
   - In general, induct by deleting a vertex of degree at most two (induced subgraphs are minors,
     hence planar).
2. **`Count.lean`**: the planarization of a good drawing has at least `e + 2|X|` edges.
   - A crossing has four distinct neighbours in the planarization.
   - A vertex `v` has at least `deg v` neighbours.
   - Together with step 1 this gives `e ≤ 3n + |X|`.
3. **`Restrict.lean`**: a good drawing restricts to `G.induce S` for any vertex set `S`.
   - The restriction keeps the crossings of edges inside `S`.
   - Its planarization is a subdivision of a subgraph of the original planarization: each new edge
     is a path segment whose interior consists of discarded crossings.
   - By *topological minor ⇒ minor* (from the Kuratowski entry) and minor-closedness of planarity,
     the restriction is planar.
4. **`Main.lean`**: the probabilistic argument of Chazelle–Sharir–Welzl.
   - Each vertex is kept with probability `p`. The expectations are computed as exact weighted
     sums over all subsets.
   - The averages give `p² e ≤ 3pn + p⁴ |X|`; taking `p = 4n/e` gives the bound.
5. **`Sanity.lean`**: the planarization of the drawing without crossings is `G`.

## Dependency

* [kuratowski](https://github.com/jtraverso/kuratowski) @ `696ec89` (PALOMAR-2026-10-15-000018) is
  pinned as a lake dependency; nothing is copied into this repository. It provides:
  - planarity and Euler's formula;
  - the face-length bounds;
  - minor-closedness of planarity;
  - `Kuratowski.TopologicalMinorModel.isMinor`.

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
