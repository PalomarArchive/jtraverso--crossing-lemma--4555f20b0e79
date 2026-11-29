/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CrossingLemma.Restrict

/-!
# The crossing lemma

`crossing_lemma`: a good drawing of a graph with `n` vertices and `e ≥ 4 n` edges has at least
`e³ / (64 n²)` crossings. The proof is the probabilistic argument of Chazelle, Sharir and
Welzl (see Aigner–Ziegler, *Proofs from THE BOOK*): keep every vertex with probability `p`;
the restricted drawing satisfies `e_S ≤ 3 n_S + k_S`; taking expectations,
`p² e ≤ 3 p n + p⁴ k`, and `p = 4 n / e` gives the bound. The expectations are computed as
exact weighted sums over all subsets of `V`.
-/

@[expose] public section

namespace CrossingLemma

open LeanPool.K5MinorFreeChoosability Finset

variable {V X : Type*} [Fintype V] [DecidableEq V]

/-! ### Weighted sums over subsets -/

/-- The weight of `S` when every vertex is kept independently with probability `p`. -/
noncomputable def weight (p : ℝ) (S : Finset V) : ℝ :=
  p ^ #S * (1 - p) ^ (Fintype.card V - #S)

theorem weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset V) : 0 ≤ weight p S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- `P(T ⊆ S) = p ^ |T|`. -/
theorem sum_weight_superset (p : ℝ) (T : Finset V) :
    ∑ S : Finset V, (if T ⊆ S then weight p S else 0) = p ^ #T := by
  rw [← sum_filter]
  have hbij : ∑ S ∈ univ.filter (T ⊆ ·), weight p S = ∑ U ∈ Tᶜ.powerset, weight p (T ∪ U) := by
    refine sum_nbij' (fun S => S \ T) (fun U => T ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro S _
      simp only [mem_coe, mem_powerset]
      intro x hx
      rw [mem_sdiff] at hx
      rw [mem_compl]
      exact hx.2
    · intro U _
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      exact subset_union_left
    · intro S hS
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
      exact union_sdiff_of_subset hS
    · intro U hU
      simp only [mem_coe, mem_powerset] at hU
      rw [union_sdiff_left]
      exact sdiff_eq_self_of_disjoint (disjoint_of_subset_right hU disjoint_compl_right).symm
    · intro S hS
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
      rw [union_sdiff_of_subset hS]
  rw [hbij]
  have hT : #T + #Tᶜ = Fintype.card V := by rw [card_compl]; have := card_le_univ T; omega
  have hterm : ∀ U ∈ Tᶜ.powerset, weight p (T ∪ U) = p ^ #T * (p ^ #U * (1 - p) ^ (#Tᶜ - #U)) := by
    intro U hU
    rw [mem_powerset] at hU
    have hdisj : Disjoint T U := disjoint_of_subset_right hU disjoint_compl_right
    have hU' := card_le_card hU
    unfold weight
    rw [card_union_of_disjoint hdisj, pow_add, mul_assoc]
    congr 3
    omega
  rw [sum_congr rfl hterm, ← mul_sum, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow, mul_one]

theorem sum_weight_mul_card (p : ℝ) :
    ∑ S : Finset V, weight p S * #S = p * Fintype.card V := by
  have : ∀ S : Finset V, weight p S * #S = ∑ v, (if {v} ⊆ S then weight p S else 0) := by
    intro S
    simp only [singleton_subset_iff]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, mul_comm]
  simp_rw [this]
  rw [sum_comm]
  simp only [sum_weight_superset, card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul]
  ring

/-! ### The crossing lemma -/

variable {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype X] [DecidableEq X]

/-- The number of edges of `G` with both ends in `S`. -/
def eIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  #(G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S)

open Classical in
/-- The number of crossings of `D` inside `S`. -/
noncomputable def kIn (D : GoodDrawing G X) (S : Finset V) : ℕ :=
  #(univ.filter fun x => D.Inside (S : Set V) x)

theorem eIn_le (D : GoodDrawing G X) (S : Finset V) :
    eIn G S ≤ 3 * #S + kIn D S := by
  classical
  have h := card_edgeFinset_le_aux (D.restrict (S : Set V))
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, card_edgeSet_induce] at h
  have e1 : Fintype.card (↑(S : Set V)) = #S := by simp
  have e2 : Fintype.card {x // D.Inside (↑S) x} = kIn D S := by
    unfold kIn
    rw [Fintype.card_subtype]
  have e3 : #(G.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ (S : Set V)) = eIn G S := by
    unfold eIn
    congr 1
  rw [e1, e2, e3] at h
  exact h

theorem inside_iff (D : GoodDrawing G X) (x : X) {d₁ d₂ : G.Dart} (h₁ : x ∈ D.cr d₁)
    (h₂ : x ∈ D.cr d₂) (hall : ∀ d, x ∈ D.cr d → d.edge = d₁.edge ∨ d.edge = d₂.edge)
    (S : Finset V) : D.Inside (S : Set V) x ↔ {d₁.fst, d₁.snd, d₂.fst, d₂.snd} ⊆ S := by
  constructor
  · intro h v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (h d₁ h₁).1
    · exact (h d₁ h₁).2
    · exact (h d₂ h₂).1
    · exact (h d₂ h₂).2
  · intro h d hd
    have hS : ∀ dd : G.Dart, dd.fst ∈ S → dd.snd ∈ S → d.edge = dd.edge →
        d.fst ∈ (S : Set V) ∧ d.snd ∈ (S : Set V) := fun dd h1 h2 he =>
      GoodDrawing.fst_snd_mem_of_edge_eq (S : Set V) he ⟨h1, h2⟩
    rcases hall d hd with he | he
    · exact hS d₁ (h (by simp)) (h (by simp)) he
    · exact hS d₂ (h (by simp)) (h (by simp)) he

theorem sum_weight_mul_eIn (p : ℝ) :
    ∑ S : Finset V, weight p S * eIn G S = p ^ 2 * #G.edgeFinset := by
  have : ∀ S : Finset V, weight p S * eIn G S =
      ∑ e ∈ G.edgeFinset, (if ∀ v ∈ e, v ∈ S then weight p S else 0) := by
    intro S
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  simp_rw [this]
  rw [sum_comm]
  rw [show p ^ 2 * (#G.edgeFinset : ℝ) = ∑ _e ∈ G.edgeFinset, p ^ 2 by simp [mul_comm]]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | h a b =>
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
  have : ∀ S : Finset V, (∀ v ∈ s(a, b), v ∈ S) ↔ {a, b} ⊆ S := by
    intro S
    simp [insert_subset_iff]
  simp_rw [this]
  rw [sum_weight_superset, card_pair he.ne]

theorem sum_weight_mul_kIn (D : GoodDrawing G X) (p : ℝ) :
    ∑ S : Finset V, weight p S * kIn D S = p ^ 4 * Fintype.card X := by
  classical
  have : ∀ S : Finset V, weight p S * kIn D S =
      ∑ x, (if D.Inside (S : Set V) x then weight p S else 0) := by
    intro S
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    unfold kIn
    congr 2
  simp_rw [this]
  rw [sum_comm]
  rw [show p ^ 4 * (Fintype.card X : ℝ) = ∑ _x : X, p ^ 4 by simp [mul_comm]]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨d₁, d₂, h₁, h₂, hnd, hall⟩ := D.crossing x
  simp_rw [inside_iff D x h₁ h₂ hall]
  rw [sum_weight_superset]
  congr 1
  rw [show ({d₁.fst, d₁.snd, d₂.fst, d₂.snd} : Finset V) =
    [d₁.fst, d₁.snd, d₂.fst, d₂.snd].toFinset by simp, List.toFinset_card_of_nodup hnd]
  rfl

/-- **The crossing lemma** (Ajtai–Chvátal–Newborn–Szemerédi 1982, Leighton 1983): a good
drawing of a graph with `n` vertices and `e ≥ 4 n` edges has at least `e³ / (64 n²)`
crossings. -/
theorem crossing_lemma_aux (D : GoodDrawing G X) (h : 4 * Fintype.card V ≤ #G.edgeFinset) :
    #G.edgeFinset ^ 3 ≤ 64 * Fintype.card V ^ 2 * Fintype.card X := by
  set n := Fintype.card V
  set e := #G.edgeFinset
  set k := Fintype.card X
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hn
    have he : e = 0 := by
      simp only [e, card_eq_zero]
      ext x
      induction x using Sym2.ind with
      | h a => exact isEmptyElim a
    simp [he]
  have hepos : 0 < e := by omega
  -- the averaged inequality `p² e ≤ 3 p n + p⁴ k`
  set p : ℝ := 4 * n / e
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hepos)]
    exact_mod_cast h
  have hsum : ∑ S : Finset V, weight p S * eIn G S ≤
      ∑ S : Finset V, weight p S * (3 * #S + kIn D S) :=
    sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (by exact_mod_cast eIn_le D S)
      (weight_nonneg hp0 hp1 S)
  have hsum' : p ^ 2 * e ≤ 3 * (p * n) + p ^ 4 * k := by
    calc p ^ 2 * (e : ℝ) = ∑ S : Finset V, weight p S * eIn G S := (sum_weight_mul_eIn p).symm
      _ ≤ ∑ S : Finset V, weight p S * (3 * #S + kIn D S) := hsum
      _ = ∑ S : Finset V, (3 * (weight p S * #S) + weight p S * kIn D S) :=
          sum_congr rfl fun S _ => by ring
      _ = 3 * (p * n) + p ^ 4 * k := by
          rw [sum_add_distrib, ← mul_sum, sum_weight_mul_card, sum_weight_mul_kIn]
  -- substitute `p = 4 n / e`
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he' : (0 : ℝ) < e := by exact_mod_cast hepos
  have key : (4 : ℝ) * n ^ 2 * e ^ 3 ≤ 256 * n ^ 4 * k := by
    have h1 : p ^ 2 * e = 16 * n ^ 2 / e := by
      simp only [p]; field_simp; ring
    have h2 : 3 * (p * n) = 12 * n ^ 2 / e := by
      simp only [p]; field_simp; ring
    have h3 : p ^ 4 * k = 256 * n ^ 4 * k / e ^ 4 := by
      simp only [p]; field_simp; ring
    rw [h1, h2, h3] at hsum'
    rw [div_add_div _ _ he'.ne' (by positivity), div_le_div_iff₀ he' (by positivity)] at hsum'
    have h5 : (e : ℝ) ^ 2 * (4 * n ^ 2 * e ^ 3) ≤ e ^ 2 * (256 * n ^ 4 * k) := by
      have := hsum'
      ring_nf at this ⊢
      linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have : (e : ℝ) ^ 3 ≤ 64 * n ^ 2 * k := by
    have h4 : (0 : ℝ) < 4 * n ^ 2 := by positivity
    nlinarith
  exact_mod_cast this

end CrossingLemma
