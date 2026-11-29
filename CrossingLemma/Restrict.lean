/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CrossingLemma.Count
public import Kuratowski.TopToMinor

/-!
# Restricting a good drawing to a set of vertices

For `S ⊆ V`, a good drawing of `G` restricts to a good drawing of `G.induce S` whose crossings
are the crossings `x` all of whose edges have both ends in `S` (`Inside D S x`). The planarization
of the restriction is a subdivision of (a subgraph of) the planarization of `D`: each of its edges
is a segment of a planarization path whose interior consists of discarded crossings. By the
theorem that a topological minor is a minor (Kuratowski entry) and minor-closedness of planarity,
the restriction is again planar (`GoodDrawing.restrict`).
-/

@[expose] public section

namespace CrossingLemma

open LeanPool.K5MinorFreeChoosability Finset

/-! ### Lists -/

section Lists

variable {α β : Type*}

theorem split_unique {z : α} : ∀ {s t s' t' : List α}, (s ++ z :: t).Nodup →
    s ++ z :: t = s' ++ z :: t' → s = s' ∧ t = t'
  | [], t, [], t', _, h => by simpa using h
  | [], t, c :: s', t', hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hn
  | c :: s, t, [], t', hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hn
  | c :: s, t, c' :: s', t', hn, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_unique (List.nodup_cons.1 hn).2 h
    exact ⟨by rw [this.1], this.2⟩

theorem first_some_unique (g : α → Option β) {a a₂ : α} {p p₂ : List α} (ha : (g a).isSome)
    (ha₂ : (g a₂).isSome) : ∀ {m m₂ : List α}, (∀ z ∈ m, g z = none) →
      (∀ z ∈ m₂, g z = none) → m ++ a :: p = m₂ ++ a₂ :: p₂ → a = a₂
  | [], [], _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact h.1
  | [], c :: m₂, _, h₂, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [h₂ a (by simp)] at ha
  | c :: m, [], h₁, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [h₁ c (by simp)] at ha₂
  | c :: m, c' :: m₂, h₁, h₂, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact first_some_unique g ha ha₂ (fun z hz => h₁ z (by simp [hz]))
      (fun z hz => h₂ z (by simp [hz])) h.2

/-- Two segments of a list with `g`-defined ends and `g`-undefined interiors that share an
interior element coincide. -/
theorem segment_unique (g : α → Option β) {L m n : List α} {a b c e v : α} (hL : L.Nodup)
    (h₁ : (a :: m ++ [b]) <:+: L) (h₂ : (c :: n ++ [e]) <:+: L) (ha : (g a).isSome)
    (hb : (g b).isSome) (hc : (g c).isSome) (he : (g e).isSome) (hm : ∀ z ∈ m, g z = none)
    (hn : ∀ z ∈ n, g z = none) (hvm : v ∈ m) (hvn : v ∈ n) : a = c ∧ b = e := by
  obtain ⟨P, Q, rfl⟩ := h₁
  obtain ⟨P', Q', hL'⟩ := h₂
  obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hvm
  obtain ⟨n₁, n₂, rfl⟩ := List.append_of_mem hvn
  have e1 : P ++ (a :: (m₁ ++ v :: m₂) ++ [b]) ++ Q = (P ++ a :: m₁) ++ v :: (m₂ ++ b :: Q) := by
    simp
  have e2 : P' ++ (c :: (n₁ ++ v :: n₂) ++ [e]) ++ Q' =
      (P' ++ c :: n₁) ++ v :: (n₂ ++ e :: Q') := by simp
  rw [e1] at hL hL'
  rw [e2] at hL'
  obtain ⟨k1, k2⟩ := split_unique hL hL'.symm
  refine ⟨?_, first_some_unique g hb he (fun z hz => hm z (by simp [hz]))
    (fun z hz => hn z (by simp [hz])) k2⟩
  have k1' := congrArg List.reverse k1
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    at k1'
  exact first_some_unique g ha hc (fun z hz => hm z (by simp_all))
    (fun z hz => hn z (by simp_all)) k1'

theorem head_filterMap (g : α → Option β) {b' : β} : ∀ {t : List α},
    (t.filterMap g).head? = some b' → ∃ m b q, t = m ++ b :: q ∧ g b = some b' ∧
      ∀ z ∈ m, g z = none
  | [], h => by simp at h
  | c :: t, h => by
    rcases hgc : g c with _ | c'
    · rw [List.filterMap_cons_none hgc] at h
      obtain ⟨m, b, q, rfl, hb, hm⟩ := head_filterMap g h
      exact ⟨c :: m, b, q, rfl, hb, fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hgc
        · exact hm z hz⟩
    · rw [List.filterMap_cons_some hgc] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      exact ⟨[], c, t, rfl, by rw [hgc, h], by simp⟩

theorem infix_filterMap (g : α → Option β) {a' b' : β} : ∀ {l : List α},
    [a', b'] <:+: l.filterMap g → ∃ a m b, (a :: m ++ [b]) <:+: l ∧ g a = some a' ∧
      g b = some b' ∧ ∀ z ∈ m, g z = none
  | [], h => by simpa using h.length_le
  | c :: t, h => by
    rcases hgc : g c with _ | c'
    · rw [List.filterMap_cons_none hgc] at h
      obtain ⟨a, m, b, hinf, ha, hb, hm⟩ := infix_filterMap g h
      exact ⟨a, m, b, List.infix_cons hinf, ha, hb, hm⟩
    · rw [List.filterMap_cons_some hgc, infix_pair_cons_iff] at h
      rcases h with ⟨rfl, h⟩ | h
      · obtain ⟨m, b, q, rfl, hb, hm⟩ := head_filterMap g h
        exact ⟨c, m, b, ⟨[], q, by simp⟩, hgc, hb, hm⟩
      · obtain ⟨a, m, b, hinf, ha, hb, hm⟩ := infix_filterMap g h
        exact ⟨a, m, b, List.infix_cons hinf, ha, hb, hm⟩

theorem exists_walk_support {W : Type*} {H : SimpleGraph W} : ∀ (m : List W) {a b : W},
    (∀ p q, [p, q] <:+: a :: m ++ [b] → H.Adj p q) →
      ∃ w : H.Walk a b, w.support = a :: m ++ [b]
  | [], a, b, h => ⟨.cons (h a b ⟨[], [], rfl⟩) .nil, by simp⟩
  | c :: m, a, b, h => by
    obtain ⟨w, hw⟩ := exists_walk_support m (a := c) (b := b)
      (fun p q hpq => h p q (List.infix_cons hpq))
    exact ⟨.cons (h a c ⟨[], m ++ [b], by simp⟩) w, by simp [hw]⟩

end Lists

/-! ### The restricted drawing -/

variable {V X : Type*} {G : SimpleGraph V}

theorem walkList_symm {cr : G.Dart → List X} (hcr : ∀ d, cr d.symm = (cr d).reverse)
    (d : G.Dart) : walkList G cr d.symm = (walkList G cr d).reverse := by
  simp [walkList, hcr, List.map_reverse]

namespace GoodDrawing

variable (D : GoodDrawing G X) (S : Set V)

/-- The crossings all of whose edges have both ends in `S`. -/
def Inside (x : X) : Prop := ∀ d, x ∈ D.cr d → d.fst ∈ S ∧ d.snd ∈ S

/-- A dart of `G.induce S`, as a dart of `G`. -/
def liftD (d : (G.induce S).Dart) : G.Dart := ⟨(d.fst.1, d.snd.1), d.adj⟩

theorem liftD_symm (d : (G.induce S).Dart) : liftD S d.symm = (liftD S d).symm := rfl

theorem edge_liftD (d : (G.induce S).Dart) : (liftD S d).edge = d.edge.map Subtype.val := by
  simp [liftD, SimpleGraph.Dart.edge]

theorem edge_injective_liftD {d d' : (G.induce S).Dart} (h : (liftD S d).edge = (liftD S d').edge) :
    d.edge = d'.edge := by
  rw [edge_liftD, edge_liftD] at h
  exact Sym2.map.injective Subtype.val_injective h

open Classical in
/-- Keep a crossing if it is inside `S`. -/
noncomputable def xmap (x : X) : Option {x // D.Inside S x} :=
  if h : D.Inside S x then some ⟨x, h⟩ else none

open Classical in
/-- Keep a vertex of the planarization if it is in `S` or a crossing inside `S`. -/
noncomputable def gmap : V ⊕ X → Option (S ⊕ {x // D.Inside S x})
  | Sum.inl v => if h : v ∈ S then some (Sum.inl ⟨v, h⟩) else none
  | Sum.inr x => (D.xmap S x).map Sum.inr

/-- The crossings of the restricted drawing on a dart of `G.induce S`. -/
noncomputable def crR (d : (G.induce S).Dart) : List {x // D.Inside S x} :=
  (D.cr (liftD S d)).filterMap (D.xmap S)

theorem mem_crR {d : (G.induce S).Dart} {x : {x // D.Inside S x}} :
    x ∈ D.crR S d ↔ x.1 ∈ D.cr (liftD S d) := by
  unfold crR xmap
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, hxy⟩
    split_ifs at hxy with h
    · cases hxy; exact hy
  · intro hx
    exact ⟨x.1, hx, by rw [dif_pos x.2]⟩

/-- The embedding of the restricted planarization's vertices. -/
def vtx : S ⊕ {x // D.Inside S x} → V ⊕ X := Sum.map Subtype.val Subtype.val

theorem vtx_injective : Function.Injective (D.vtx S) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩

theorem gmap_vtx (w : S ⊕ {x // D.Inside S x}) : D.gmap S (D.vtx S w) = some w := by
  rcases w with ⟨v, hv⟩ | ⟨x, hx⟩
  · simp [gmap, vtx, hv]
  · simp [gmap, vtx, xmap, hx]

theorem eq_vtx_of_gmap {z : V ⊕ X} {w : S ⊕ {x // D.Inside S x}} (h : D.gmap S z = some w) :
    z = D.vtx S w := by
  rcases z with v | x
  · simp only [gmap] at h
    split_ifs at h with hv
    cases h; rfl
  · simp only [gmap, xmap, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    split_ifs at hy with hx
    cases hy; rfl

theorem walkList_crR (d : (G.induce S).Dart) :
    walkList (G.induce S) (D.crR S) d = (walkList G D.cr (liftD S d)).filterMap (D.gmap S) := by
  have h1 : D.gmap S (Sum.inl (liftD S d).fst) = some (Sum.inl d.fst) :=
    D.gmap_vtx S (Sum.inl d.fst)
  have h2 : D.gmap S (Sum.inl (liftD S d).snd) = some (Sum.inl d.snd) :=
    D.gmap_vtx S (Sum.inl d.snd)
  unfold walkList crR
  rw [List.filterMap_cons_some h1, List.filterMap_append, List.filterMap_cons_some h2,
    List.filterMap_nil, List.filterMap_map, List.map_filterMap]
  rfl

theorem crR_symm (d : (G.induce S).Dart) : D.crR S d.symm = (D.crR S d).reverse := by
  rw [crR, crR, liftD_symm, D.cr_symm, List.filterMap_reverse]

theorem fst_snd_mem_of_edge_eq {d dd : G.Dart} (he : d.edge = dd.edge)
    (hS : dd.fst ∈ S ∧ dd.snd ∈ S) : d.fst ∈ S ∧ d.snd ∈ S := by
  rcases (SimpleGraph.dart_edge_eq_iff _ _).1 he with rfl | rfl
  · exact hS
  · exact ⟨hS.2, hS.1⟩

/-- Every edge of the restricted planarization is a segment of a planarization path. -/
theorem exists_seg {w w' : S ⊕ {x // D.Inside S x}}
    (h : (planarization (G.induce S) (D.crR S)).Adj w w') :
    ∃ (dd : G.Dart) (m : List (V ⊕ X)), (dd.fst ∈ S ∧ dd.snd ∈ S) ∧
      (D.vtx S w :: m ++ [D.vtx S w']) <:+: walkList G D.cr dd ∧
        ∀ z ∈ m, D.gmap S z = none := by
  rw [planarization, SimpleGraph.fromRel_adj] at h
  have key : ∀ d : (G.induce S).Dart, [w, w'] <:+: walkList (G.induce S) (D.crR S) d →
      ∃ (dd : G.Dart) (m : List (V ⊕ X)), (dd.fst ∈ S ∧ dd.snd ∈ S) ∧
        (D.vtx S w :: m ++ [D.vtx S w']) <:+: walkList G D.cr dd ∧
          ∀ z ∈ m, D.gmap S z = none := by
    intro d hd
    rw [walkList_crR] at hd
    obtain ⟨a, m, b, hinf, ha, hb, hm⟩ := infix_filterMap _ hd
    rw [D.eq_vtx_of_gmap S ha, D.eq_vtx_of_gmap S hb] at hinf
    exact ⟨liftD S d, m, ⟨d.fst.2, d.snd.2⟩, hinf, hm⟩
  rcases h.2 with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact key d hd
  · refine key d.symm ?_
    rw [walkList_symm (D.crR_symm S)]
    have := List.reverse_infix.2 hd
    simpa using this

theorem exists_path {w w' : S ⊕ {x // D.Inside S x}}
    (h : (planarization (G.induce S) (D.crR S)).Adj w w') :
    ∃ p : (planarization G D.cr).Walk (D.vtx S w) (D.vtx S w'),
      ∃ (dd : G.Dart) (m : List (V ⊕ X)), (dd.fst ∈ S ∧ dd.snd ∈ S) ∧
        (D.vtx S w :: m ++ [D.vtx S w']) <:+: walkList G D.cr dd ∧
          (∀ z ∈ m, D.gmap S z = none) ∧ p.support = D.vtx S w :: m ++ [D.vtx S w'] := by
  obtain ⟨dd, m, hS, hinf, hm⟩ := D.exists_seg S h
  obtain ⟨p, hp⟩ := exists_walk_support (H := planarization G D.cr) m fun a b hab => by
    have h2 := hab.trans hinf
    refine adj_of_infix ?_ h2
    have := h2.nodup (walkList_nodup D dd)
    simpa using this
  exact ⟨p, dd, m, hS, hinf, hm, hp⟩

/-- The restricted planarization is a topological minor of the planarization. -/
noncomputable def topologicalMinorModel :
    Kuratowski.TopologicalMinorModel (planarization G D.cr)
      (planarization (G.induce S) (D.crR S)) where
  vertex := ⟨D.vtx S, D.vtx_injective S⟩
  path _ _ h := Classical.choose (D.exists_path S h)
  path_isPath _ _ h := by
    obtain ⟨dd, m, -, hinf, -, hsupp⟩ := Classical.choose_spec (D.exists_path S h)
    rw [SimpleGraph.Walk.isPath_def, hsupp]
    exact hinf.nodup (walkList_nodup D dd)
  path_branch w w' h u hu := by
    obtain ⟨dd, m, -, -, hm, hsupp⟩ := Classical.choose_spec (D.exists_path S h)
    change D.vtx S u ∈ _ at hu
    rw [hsupp] at hu
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hu
    rcases hu with hu | hu | hu
    · exact Or.inl (D.vtx_injective S hu)
    · have := hm _ hu
      rw [gmap_vtx] at this
      exact absurd this (by simp)
    · exact Or.inr (D.vtx_injective S hu)
  path_disjoint w₁ w₁' h₁ w₂ w₂' h₂ hne v hv₁ hv₂ := by
    by_contra hvr
    obtain ⟨dd₁, m₁, hS₁, hinf₁, hm₁, hsupp₁⟩ := Classical.choose_spec (D.exists_path S h₁)
    obtain ⟨dd₂, m₂, hS₂, hinf₂, hm₂, hsupp₂⟩ := Classical.choose_spec (D.exists_path S h₂)
    change v ∈ (Classical.choose (D.exists_path S h₁)).support at hv₁
    change v ∈ (Classical.choose (D.exists_path S h₂)).support at hv₂
    rw [hsupp₁] at hv₁
    rw [hsupp₂] at hv₂
    have hrange : ∀ w, v ≠ D.vtx S w := fun w hw => hvr ⟨w, hw.symm⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hv₁ hv₂
    have hv₁' : v ∈ m₁ := by
      rcases hv₁ with h | h | h
      · exact absurd h (hrange _)
      · exact h
      · exact absurd h (hrange _)
    have hv₂' : v ∈ m₂ := by
      rcases hv₂ with h | h | h
      · exact absurd h (hrange _)
      · exact h
      · exact absurd h (hrange _)
    have hgv := hm₁ v hv₁'
    -- `v` is a discarded crossing on both paths
    have hw₁ : v ∈ walkList G D.cr dd₁ := hinf₁.subset (by simp [hv₁'])
    have hw₂ : v ∈ walkList G D.cr dd₂ := hinf₂.subset (by simp [hv₂'])
    rw [mem_walkList] at hw₁ hw₂
    rcases hw₁ with rfl | rfl | ⟨z, hz₁, rfl⟩
    · simp [gmap, hS₁.1] at hgv
    · simp [gmap, hS₁.2] at hgv
    rcases hw₂ with h | h | ⟨z', hz₂, h⟩
    · simp at h
    · simp at h
    cases h
    have hz : ¬ D.Inside S z := by
      intro hz
      simp [gmap, xmap, hz] at hgv
    -- the two paths lie on the same edge
    have hedge : dd₁.edge = dd₂.edge := by
      by_contra hne'
      apply hz
      intro d hd
      obtain ⟨d₁, d₂, -, -, -, hall⟩ := D.crossing z
      have e := hall d hd
      have e1 := hall dd₁ hz₁
      have e2 := hall dd₂ hz₂
      rcases e with e | e <;> rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
      · exact absurd (e1.trans e2.symm) hne'
      · exact fst_snd_mem_of_edge_eq S (e.trans e1.symm) hS₁
      · exact fst_snd_mem_of_edge_eq S (e.trans e2.symm) hS₂
      · exact absurd (e1.trans e2.symm) hne'
      · exact absurd (e1.trans e2.symm) hne'
      · exact fst_snd_mem_of_edge_eq S (e.trans e2.symm) hS₂
      · exact fst_snd_mem_of_edge_eq S (e.trans e1.symm) hS₁
      · exact absurd (e1.trans e2.symm) hne'
    have hsome : ∀ w, (D.gmap S (D.vtx S w)).isSome := fun w => by rw [gmap_vtx]; rfl
    have hL := walkList_nodup D dd₁
    rcases (SimpleGraph.dart_edge_eq_iff _ _).1 hedge.symm with rfl | rfl
    · obtain ⟨k1, k2⟩ := segment_unique (D.gmap S) hL hinf₁ hinf₂ (hsome _) (hsome _) (hsome _)
        (hsome _) hm₁ hm₂ hv₁' hv₂'
      exact hne (by rw [D.vtx_injective S k1, D.vtx_injective S k2])
    · rw [walkList_symm D.cr_symm] at hinf₂
      have h3 := List.reverse_infix.2 hinf₂
      rw [List.reverse_reverse] at h3
      have hrev : (D.vtx S w₂ :: m₂ ++ [D.vtx S w₂']).reverse =
          D.vtx S w₂' :: m₂.reverse ++ [D.vtx S w₂] := by simp
      rw [hrev] at h3
      obtain ⟨k1, k2⟩ := segment_unique (D.gmap S) hL hinf₁ h3 (hsome _) (hsome _) (hsome _)
        (hsome _) hm₁ (fun z hz => hm₂ z (List.mem_reverse.1 hz)) hv₁' (List.mem_reverse.2 hv₂')
      exact hne (by rw [D.vtx_injective S k1, D.vtx_injective S k2, Sym2.eq_swap])

/-- **Restriction of a good drawing** to `G.induce S`: the crossings are those inside `S`. -/
noncomputable def restrict [Finite V] [Finite X] : GoodDrawing (G.induce S) {x // D.Inside S x} where
  cr := D.crR S
  cr_symm := D.crR_symm S
  nodup d := List.Nodup.filterMap (fun a a' b ha ha' => by
      unfold xmap at ha ha'
      split_ifs at ha ha' with h h'
      · simp only [Option.mem_def, Option.some.injEq] at ha ha'
        exact congrArg Subtype.val (ha.trans ha'.symm)
      all_goals simp at ha ha') (D.nodup _)
  crossing := by
    rintro ⟨x, hx⟩
    obtain ⟨d₁, d₂, h₁, h₂, hnd, hall⟩ := D.crossing x
    have s₁ := hx d₁ h₁
    have s₂ := hx d₂ h₂
    let e₁ : (G.induce S).Dart := ⟨(⟨d₁.fst, s₁.1⟩, ⟨d₁.snd, s₁.2⟩), d₁.adj⟩
    let e₂ : (G.induce S).Dart := ⟨(⟨d₂.fst, s₂.1⟩, ⟨d₂.snd, s₂.2⟩), d₂.adj⟩
    have he₁ : liftD S e₁ = d₁ := rfl
    have he₂ : liftD S e₂ = d₂ := rfl
    refine ⟨e₁, e₂, D.mem_crR S |>.2 h₁, D.mem_crR S |>.2 h₂, ?_, fun d hd => ?_⟩
    · exact List.Nodup.of_map Subtype.val hnd
    · rw [D.mem_crR S] at hd
      rcases hall _ hd with h | h
      · exact Or.inl (edge_injective_liftD S (h.trans (by rw [he₁])))
      · exact Or.inr (edge_injective_liftD S (h.trans (by rw [he₂])))
  crossOnce := by
    rintro d₁ d₂ hne ⟨x, hx⟩ ⟨y, hy⟩ hx₁ hx₂ hy₁ hy₂
    rw [D.mem_crR S] at hx₁ hx₂ hy₁ hy₂
    exact Subtype.ext (D.crossOnce _ _ (fun h => hne (edge_injective_liftD S h)) x y hx₁ hx₂
      hy₁ hy₂)
  planar := by
    obtain ⟨M⟩ := Kuratowski.TopologicalMinorModel.isMinor (D.topologicalMinorModel S)
    exact D.planar.of_isMinor ⟨⟨M.branch, M.branch_nonempty, M.branch_connected,
      M.branch_disjoint, M.branch_adjacent⟩⟩

end GoodDrawing

end CrossingLemma
