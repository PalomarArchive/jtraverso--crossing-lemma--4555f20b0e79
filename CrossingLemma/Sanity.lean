/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CrossingLemma.Defs
public import LeanPool.K5MinorFreeChoosability.Planar.MinorClosed

/-!
# Good drawings without crossings are plane maps

`isPlanar_iff_nonempty_goodDrawing`: `G` has a good drawing with no crossings if and only if `G`
is planar (the planarization of the empty drawing is `G` itself).
-/

@[expose] public section

namespace CrossingLemma

open LeanPool.K5MinorFreeChoosability

variable {V : Type*} {G : SimpleGraph V}

theorem infix_pair_pair {α : Type*} {a b c d : α} : [a, b] <:+: [c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have := h.eq_of_length (by simp)
    simpa using this
  · rintro ⟨rfl, rfl⟩
    exact List.infix_refl _

/-- The planarization of the drawing without crossings is `G`. -/
def planarizationEmptyIso : planarization G (fun _ => ([] : List Empty)) ≃g G where
  toEquiv := Equiv.sumEmpty V Empty
  map_rel_iff' := by
    rintro (u | e) (v | f)
    rotate_left
    · exact f.elim
    · exact e.elim
    · exact e.elim
    simp only [Equiv.sumEmpty_apply_inl, planarization, SimpleGraph.fromRel_adj, walkList,
      List.map_nil, List.nil_append, ne_eq, Sum.inl.injEq]
    simp only [infix_pair_pair, Sum.inl.injEq]
    constructor
    · intro h
      exact ⟨h.ne, Or.inl ⟨⟨(u, v), h⟩, rfl, rfl⟩⟩
    · rintro ⟨-, ⟨d, rfl, rfl⟩ | ⟨d, rfl, rfl⟩⟩
      · exact d.adj
      · exact d.adj.symm

/-- **Sanity check:** `G` has a good drawing without crossings if and only if it is planar. -/
theorem isPlanar_iff_nonempty_goodDrawing_aux [Finite V] :
    IsPlanar G ↔ Nonempty (GoodDrawing G Empty) := by
  constructor
  · intro hG
    exact ⟨{
      cr := fun _ => []
      cr_symm := fun _ => rfl
      nodup := fun _ => List.nodup_nil
      crossing := fun x => x.elim
      crossOnce := fun _ _ _ x => x.elim
      planar := isPlanar_of_iso hG planarizationEmptyIso }⟩
  · rintro ⟨D⟩
    have hcr : D.cr = fun _ => [] := funext fun d => List.eq_nil_iff_forall_not_mem.2 fun x =>
      x.elim
    have := D.planar
    rw [hcr] at this
    exact isPlanar_of_iso this planarizationEmptyIso.symm

end CrossingLemma
