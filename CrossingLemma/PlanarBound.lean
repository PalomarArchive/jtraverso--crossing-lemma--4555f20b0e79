/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import LeanPool.K5MinorFreeChoosability.Planar.Nonplanar

/-!
# A planar graph on `n` vertices has at most `3 n` edges

* `card_edgeSet_induce`: the edges of `H.induce S` are the edges of `H` inside `S`;
* `isPlanar_induce`: induced subgraphs of planar graphs are planar;
* `card_edgeSet_le_of_isPlanar`: `|E(H)| ≤ 3 |V(H)|` for a finite planar graph. With minimum
  degree at least two this is Euler's formula plus the face-length bound; in general a vertex of
  degree at most two is removed.
-/

@[expose] public section

namespace CrossingLemma

open LeanPool.K5MinorFreeChoosability Equiv Equiv.Perm Finset

variable {W : Type*}

/-- The edges of `H.induce S` correspond to the edges of `H` with both ends in `S`. -/
theorem card_edgeSet_induce [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (S : Set W) [DecidablePred (· ∈ S)] :
    Nat.card (H.induce S).edgeSet = #(H.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S) := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  rw [← card_map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩]
  congr 1
  ext e
  induction e using Sym2.ind with
  | h a b =>
  simp only [mem_map, SimpleGraph.mem_edgeFinset, Function.Embedding.coeFn_mk, mem_filter]
  constructor
  · rintro ⟨e', he', hee'⟩
    induction e' using Sym2.ind with
    | h a' b' =>
    rw [Sym2.map_mk] at hee'
    rw [← hee']
    refine ⟨he', fun x hx => ?_⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact a'.2
    · exact b'.2
  · rintro ⟨he, hS⟩
    refine ⟨s(⟨a, hS a (Sym2.mem_mk_left a b)⟩, ⟨b, hS b (Sym2.mem_mk_right a b)⟩), he, ?_⟩
    rw [Sym2.map_mk]

/-- An induced subgraph of a planar graph is planar. -/
theorem isPlanar_induce [Finite W] {H : SimpleGraph W} (hH : IsPlanar H) (S : Set W) :
    IsPlanar (H.induce S) := by
  refine hH.of_isMinor ⟨{
    branch := fun w => {w.1}
    branch_nonempty := fun w => singleton_nonempty _
    branch_connected := fun w => ?_
    branch_disjoint := fun w w' hne => disjoint_singleton.2 fun h => hne (Subtype.ext h)
    branch_adjacent := fun w w' h => ⟨w.1, mem_singleton_self _, w'.1, mem_singleton_self _, h⟩ }⟩
  have hsub : ∀ a b : (↑({w.1} : Finset W) : Set W), a = b := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [coe_singleton, Set.mem_singleton_iff] at ha hb
    exact Subtype.ext (ha.trans hb.symm)
  have : Nonempty (↑({w.1} : Finset W) : Set W) := ⟨⟨w.1, by simp⟩⟩
  exact ⟨fun a b => by rw [hsub a b]⟩

/-- The rotation cycles are at most the vertices. -/
theorem cycleCount_rot_le [Finite W] {H : SimpleGraph W} {σ : Perm H.Dart}
    (hσ : IsRotationSystem H σ) : cycleCount σ ≤ Nat.card W := by
  unfold cycleCount numClasses
  refine Nat.card_le_card_of_injective (Quotient.lift (fun d : H.Dart => d.fst) fun a b h =>
    r_eq_of_sameCycle (r := id) (fun z => hσ.fst_apply z) h) fun p q hpq => ?_
  induction p using Quotient.inductionOn with
  | h a =>
  induction q using Quotient.inductionOn with
  | h b =>
  exact Quotient.sound (hσ.sameCycle a b hpq)

/-- With minimum degree at least two, `|E| ≤ 3 |V|`. -/
theorem card_edgeSet_le_of_two_le [Finite W] {H : SimpleGraph W} (hH : IsPlanar H)
    (hdeg : ∀ v, 2 ≤ Nat.card {u // H.Adj v u}) : Nat.card H.edgeSet ≤ 3 * Nat.card W := by
  obtain ⟨P⟩ := hH
  have : Finite H.Dart :=
    Finite.of_injective (fun d : H.Dart => d.toProd) fun a b h => SimpleGraph.Dart.ext a b h
  have h0 := P.eulerDefect_eq_zero
  have hα := card_dart_eq_two_mul H
  have hE := card_edgeSet_eq_cycleCount H
  have hφ : 3 * cycleCount (P.rot * dartSymm H) ≤ Nat.card H.Dart :=
    mul_numClasses_le _ 3 fun d => three_le_card_face P.isRotationSystem hdeg d
  have hV := cycleCount_rot_le P.isRotationSystem
  unfold eulerDefect at h0
  omega

/-- **A planar graph on `n` vertices has at most `3 n` edges.** -/
theorem card_edgeSet_le_of_isPlanar : ∀ (n : ℕ) {W : Type*} [Fintype W] {H : SimpleGraph W},
    Fintype.card W = n → IsPlanar H → Nat.card H.edgeSet ≤ 3 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W _ H hn hH
  classical
  by_cases hv : ∃ v, Nat.card {u // H.Adj v u} ≤ 2
  · obtain ⟨v, hv⟩ := hv
    have hpos : 0 < n := by rw [← hn]; exact Fintype.card_pos_iff.2 ⟨v⟩
    have hcard : Fintype.card (({v}ᶜ : Set W)) = n - 1 := by
      rw [Fintype.card_compl_set, hn]
      simp
    have h1 := ih (n - 1) (by omega) (H := H.induce ({v}ᶜ : Set W)) hcard (isPlanar_induce hH _)
    rw [card_edgeSet_induce] at h1
    have h2 : #(H.edgeFinset.filter fun e => ¬ ∀ x ∈ e, x ∈ ({v}ᶜ : Set W)) ≤
        Nat.card {u // H.Adj v u} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← SimpleGraph.neighborFinset_eq_filter,
        SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
      refine card_le_card fun e he => ?_
      simp only [mem_filter, SimpleGraph.mem_edgeFinset, Set.mem_compl_iff,
        Set.mem_singleton_iff, not_forall, not_not] at he
      obtain ⟨he, x, hx, rfl⟩ := he
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨he, hx⟩
    have h3 := card_filter_add_card_filter_not (s := H.edgeFinset)
      (fun e => ∀ x ∈ e, x ∈ ({v}ᶜ : Set W))
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    omega
  · push_neg at hv
    have := card_edgeSet_le_of_two_le hH fun v => (hv v).le.trans' (by omega)
    rwa [Nat.card_eq_fintype_card (α := W), hn] at this

end CrossingLemma
