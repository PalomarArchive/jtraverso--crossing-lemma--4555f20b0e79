/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CrossingLemma.Defs
public import CrossingLemma.PlanarBound

/-!
# The planarization of a good drawing has at least `|E| + 2 |X|` edges

In the planarization `H`, a crossing `x` has four distinct neighbours (its predecessor and
successor on each of its two edges), and a vertex `v` of `G` has at least `deg_G v` neighbours
(the first vertex after `v` on each edge at `v`). Hence `2 |E(H)| ≥ 4 |X| + 2 |E(G)|`; with
`|E(H)| ≤ 3 (|V| + |X|)` this gives `|E(G)| ≤ 3 |V| + |X|` (`card_edgeFinset_le`).
-/

@[expose] public section

namespace CrossingLemma

open LeanPool.K5MinorFreeChoosability Finset

variable {V X : Type*} {G : SimpleGraph V}

/-! ### Lists -/

theorem infix_pair_cons_iff {α : Type*} {a b c : α} {t : List α} :
    [a, b] <:+: c :: t ↔ (a = c ∧ t.head? = some b) ∨ [a, b] <:+: t := by
  rw [List.infix_cons_iff]
  constructor
  · rintro (h | h)
    · left
      rcases t with _ | ⟨d, t⟩
      · simpa using h.length_le
      · rw [List.cons_prefix_cons, List.cons_prefix_cons] at h
        exact ⟨h.1, by simp [h.2.1]⟩
    · exact Or.inr h
  · rintro (⟨rfl, h⟩ | h)
    · left
      rcases t with _ | ⟨d, t⟩
      · simp at h
      · simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        simp
    · exact Or.inr h

theorem not_infix_pair_swap {α : Type*} {a b : α} : ∀ {l : List α}, l.Nodup →
    [a, b] <:+: l → [b, a] <:+: l → False
  | [], _, h, _ => by simpa using h.length_le
  | c :: t, hl, h1, h2 => by
    have hab : a ≠ b := by
      have := h1.nodup hl
      simpa using this
    rw [List.nodup_cons] at hl
    rw [infix_pair_cons_iff] at h1 h2
    rcases h1 with ⟨rfl, h1⟩ | h1 <;> rcases h2 with ⟨h2, h2'⟩ | h2
    · exact hab h2.symm
    · exact hl.1 (h2.subset (by simp))
    · exact hl.1 (h1.subset (by simp [h2]))
    · exact not_infix_pair_swap hl.2 h1 h2

/-! ### The planarization paths -/

theorem walkList_nodup (D : GoodDrawing G X) (d : G.Dart) : (walkList G D.cr d).Nodup := by
  unfold walkList
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, (D.nodup d).map Sum.inr_injective, List.nodup_singleton _, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      and_false, exists_false, false_or]
    exact d.adj.ne
  · intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [List.mem_singleton] at hb
    obtain ⟨x, -, rfl⟩ := ha
    subst hb
    simp

theorem mem_walkList {cr : G.Dart → List X} {d : G.Dart} {z : V ⊕ X} :
    z ∈ walkList G cr d ↔ z = Sum.inl d.fst ∨ z = Sum.inl d.snd ∨ ∃ x ∈ cr d, z = Sum.inr x := by
  unfold walkList
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff, or_false]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)

theorem adj_of_infix {cr : G.Dart → List X} {d : G.Dart} {a b : V ⊕ X} (hab : a ≠ b)
    (h : [a, b] <:+: walkList G cr d) : (planarization G cr).Adj a b :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, Or.inl ⟨d, h⟩⟩

/-- A crossing on the edge of `d` has a predecessor and a successor on `walkList G cr d`. -/
theorem exists_pred_succ {cr : G.Dart → List X} {d : G.Dart} {x : X} (hx : x ∈ cr d) :
    (∃ a, [a, Sum.inr x] <:+: walkList G cr d) ∧ ∃ b, [Sum.inr x, b] <:+: walkList G cr d := by
  obtain ⟨s, t, hc⟩ := List.append_of_mem hx
  unfold walkList
  rw [hc]
  constructor
  · rcases List.eq_nil_or_concat s with rfl | ⟨L, y, rfl⟩
    · exact ⟨Sum.inl d.fst, ⟨[], t.map Sum.inr ++ [Sum.inl d.snd], by simp⟩⟩
    · exact ⟨Sum.inr y, ⟨Sum.inl d.fst :: L.map Sum.inr, t.map Sum.inr ++ [Sum.inl d.snd],
        by simp⟩⟩
  · rcases t with _ | ⟨y, t⟩
    · exact ⟨Sum.inl d.snd, ⟨Sum.inl d.fst :: s.map Sum.inr, [], by simp⟩⟩
    · exact ⟨Sum.inr y, ⟨Sum.inl d.fst :: s.map Sum.inr, t.map Sum.inr ++ [Sum.inl d.snd],
        by simp⟩⟩

/-- The first vertex after `d.fst` on the planarization path of `d`. -/
def succ (cr : G.Dart → List X) (d : G.Dart) : V ⊕ X :=
  match cr d with
  | [] => Sum.inl d.snd
  | x :: _ => Sum.inr x

theorem infix_succ (cr : G.Dart → List X) (d : G.Dart) :
    [Sum.inl d.fst, succ cr d] <:+: walkList G cr d := by
  unfold succ walkList
  rcases h : cr d with _ | ⟨x, t⟩
  · exact ⟨[], [], by simp⟩
  · exact ⟨[], t.map Sum.inr ++ [Sum.inl d.snd], by simp⟩

/-! ### Degrees in the planarization -/

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype X] [DecidableEq X]

/-- Two different edges through a common crossing have no common endpoint. -/
theorem edge_eq_of_mem_of_mem (D : GoodDrawing G X) {d d' : G.Dart} {x : X} (hx : x ∈ D.cr d)
    (hx' : x ∈ D.cr d') (hv : d.fst = d'.fst ∨ d.fst = d'.snd ∨ d.snd = d'.fst ∨
      d.snd = d'.snd) : d.edge = d'.edge := by
  by_contra hne
  obtain ⟨d₁, d₂, h₁, h₂, hnd, hall⟩ := D.crossing x
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at hnd
  have e1 := hall d hx
  have e2 := hall d' hx'
  rw [SimpleGraph.dart_edge_eq_iff, SimpleGraph.dart_edge_eq_iff] at e1 e2
  rcases e1 with (rfl | rfl) | (rfl | rfl) <;> rcases e2 with (rfl | rfl) | (rfl | rfl) <;>
    simp_all [SimpleGraph.Dart.edge_symm, eq_comm]

theorem card_le_degree_inl (D : GoodDrawing G X) [DecidableRel (planarization G D.cr).Adj]
    (v : V) : G.degree v ≤ (planarization G D.cr).degree (Sum.inl v) := by
  rw [← SimpleGraph.dart_fst_fiber_card_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (succ D.cr) (fun d hd => ?_) fun d hd d' hd' h => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hd
    rw [mem_coe, SimpleGraph.mem_neighborFinset]
    refine adj_of_infix ?_ (hd ▸ infix_succ D.cr d)
    unfold succ
    rcases D.cr d with _ | ⟨x, t⟩
    · intro h
      exact d.adj.ne (hd.trans (Sum.inl_injective h))
    · simp
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hd hd'
    have hfst : d.fst = d'.fst := hd.trans hd'.symm
    have hedge : d.edge = d'.edge := by
      unfold succ at h
      rcases hc : D.cr d with _ | ⟨x, t⟩ <;> rcases hc' : D.cr d' with _ | ⟨x', t'⟩ <;>
        rw [hc, hc'] at h <;> simp only [Sum.inl.injEq, reduceCtorEq, Sum.inr.injEq] at h
      · rw [SimpleGraph.Dart.edge, SimpleGraph.Dart.edge, Sym2.mk_eq_mk_iff]
        exact Or.inl (Prod.ext hfst h)
      · subst h
        exact edge_eq_of_mem_of_mem D (x := x) (by simp [hc]) (by simp [hc']) (Or.inl hfst)
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 hedge with h | h
    · exact h
    · exfalso
      rw [h] at hfst
      exact d'.adj.ne hfst.symm

theorem four_le_degree_inr (D : GoodDrawing G X) [DecidableRel (planarization G D.cr).Adj]
    (x : X) : 4 ≤ (planarization G D.cr).degree (Sum.inr x) := by
  obtain ⟨d₁, d₂, h₁, h₂, hnd, hall⟩ := D.crossing x
  obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := exists_pred_succ h₁
  obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := exists_pred_succ h₂
  have hn₁ := walkList_nodup D d₁
  have hn₂ := walkList_nodup D d₂
  -- the two paths meet only in `inr x`
  have hcommon : ∀ z, z ∈ walkList G D.cr d₁ → z ∈ walkList G D.cr d₂ → z = Sum.inr x := by
    intro z hz1 hz2
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at hnd
    rw [mem_walkList] at hz1 hz2
    rcases hz1 with rfl | rfl | ⟨y, hy, rfl⟩ <;> rcases hz2 with h | h | ⟨y', hy', h⟩ <;>
      simp only [Sum.inl.injEq, reduceCtorEq, Sum.inr.injEq] at h <;> try (simp_all; done)
    subst h
    have hne : d₁.edge ≠ d₂.edge := by
      intro he
      rcases (SimpleGraph.dart_edge_eq_iff _ _).1 he with h | h
      · exact hnd.1.2.1 (by rw [h])
      · exact hnd.1.2.2 (by rw [h]; rfl)
    rw [D.crossOnce d₁ d₂ hne y x hy hy' h₁ h₂]
  have mem_of_infix : ∀ {l : List (V ⊕ X)} {p q : V ⊕ X}, [p, q] <:+: l → p ∈ l ∧ q ∈ l :=
    fun h => ⟨h.subset (by simp), h.subset (by simp)⟩
  have ne_x : ∀ {d : G.Dart} {p : V ⊕ X}, (walkList G D.cr d).Nodup →
      ([p, Sum.inr x] <:+: walkList G D.cr d ∨ [Sum.inr x, p] <:+: walkList G D.cr d) →
        p ≠ Sum.inr x := by
    rintro d p hn (h | h) rfl <;> simpa using h.nodup hn
  have ha₁x := ne_x hn₁ (Or.inl ha₁)
  have hb₁x := ne_x hn₁ (Or.inr hb₁)
  have ha₂x := ne_x hn₂ (Or.inl ha₂)
  have hb₂x := ne_x hn₂ (Or.inr hb₂)
  have hab₁ : a₁ ≠ b₁ := by rintro rfl; exact not_infix_pair_swap hn₁ ha₁ hb₁
  have hab₂ : a₂ ≠ b₂ := by rintro rfl; exact not_infix_pair_swap hn₂ ha₂ hb₂
  have h12 : ∀ p q, p ∈ walkList G D.cr d₁ → q ∈ walkList G D.cr d₂ → p ≠ Sum.inr x →
      p ≠ q := by
    rintro p q hp hq hpx rfl
    exact hpx (hcommon p hp hq)
  have hsub : ({a₁, b₁, a₂, b₂} : Finset (V ⊕ X)) ⊆
      (planarization G D.cr).neighborFinset (Sum.inr x) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact (adj_of_infix ha₁x ha₁).symm
    · exact adj_of_infix (Ne.symm hb₁x) hb₁
    · exact (adj_of_infix ha₂x ha₂).symm
    · exact adj_of_infix (Ne.symm hb₂x) hb₂
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_trans (le_of_eq ?_) (card_le_card hsub)
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hab₂]
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h12 _ _ (mem_of_infix hb₁).2 (mem_of_infix ha₂).1 hb₁x,
      h12 _ _ (mem_of_infix hb₁).2 (mem_of_infix hb₂).2 hb₁x⟩
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hab₁, h12 _ _ (mem_of_infix ha₁).1 (mem_of_infix ha₂).1 ha₁x,
      h12 _ _ (mem_of_infix ha₁).1 (mem_of_infix hb₂).2 ha₁x⟩

/-- The planarization has at least `|E(G)| + 2 |X|` edges. -/
theorem card_edgeSet_planarization (D : GoodDrawing G X) :
    #G.edgeFinset + 2 * Fintype.card X ≤ Nat.card (planarization G D.cr).edgeSet := by
  classical
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (planarization G D.cr)
  have hG := SimpleGraph.sum_degrees_eq_twice_card_edges G
  rw [Fintype.sum_sum_type] at hsum
  have h1 : ∑ v, G.degree v ≤ ∑ v, (planarization G D.cr).degree (Sum.inl v) :=
    sum_le_sum fun v _ => card_le_degree_inl D v
  have h2 : ∑ _x : X, 4 ≤ ∑ x, (planarization G D.cr).degree (Sum.inr x) :=
    sum_le_sum fun x _ => four_le_degree_inr D x
  simp only [sum_const, card_univ, smul_eq_mul] at h2
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- **`cr ≥ |E| - 3 |V|`:** a good drawing of `G` has at least `|E(G)| - 3 |V(G)|` crossings. -/
theorem card_edgeFinset_le_aux (D : GoodDrawing G X) :
    #G.edgeFinset ≤ 3 * Fintype.card V + Fintype.card X := by
  have h1 := card_edgeSet_planarization D
  have h2 := card_edgeSet_le_of_isPlanar _ rfl D.planar
  rw [Fintype.card_sum] at h2
  omega

end CrossingLemma
