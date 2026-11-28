import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SimpRw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Geometric helpers for focal-triangle extraction in Erdős problem 101.
The finite four-point intersection and determined-line arguments adapt
@ubuwaits's helpers in reductions/Erdos101.erdos_101.R1.lean.
This file establishes only the geometric extraction ingredients.
-/

namespace OMA.FocalGeometry

open EuclideanGeometry
open scoped Classical

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun q => q ∈ L)).card = 4 := by
  have he : ((S.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext q
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Choose one neighbor on each prescribed four-point line through `p`.
The chosen neighbors lie on distinct rays from `p`. -/
theorem rich_neighbor_set (S : Finset ℝ²) (p : ℝ²) (hpS : p ∈ S)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ D : Finset ℝ², D ⊆ S ∧ D.card = A.card ∧
      (∀ q ∈ D, q ≠ p ∧ line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
      Set.InjOn (fun q => line[ℝ, p, q]) (D : Set ℝ²) := by
  classical
  have hex : ∀ L : A, ∃ q : ℝ²,
      q ∈ S ∧ q ≠ p ∧ line[ℝ, p, q] = (L : AffineSubspace ℝ ℝ²) := by
    intro L
    obtain ⟨hpL, hL⟩ := hA L L.property
    have hpfilter : p ∈ S.filter (fun q => q ∈ (L : AffineSubspace ℝ ℝ²)) :=
      Finset.mem_filter.mpr ⟨hpS, hpL⟩
    have hcard : ((S.filter (fun q => q ∈ (L : AffineSubspace ℝ ℝ²))).erase p).card = 3 := by
      rw [Finset.card_erase_of_mem hpfilter, four_points hL]
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 <
      ((S.filter (fun q => q ∈ (L : AffineSubspace ℝ ℝ²))).erase p).card by omega)
    obtain ⟨hqp, hqfilter⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hqfilter
    exact ⟨q, hqS, hqp, line_through hL hpL hqL hqp.symm⟩
  choose f hfS hfne hfline using hex
  have hf : Function.Injective f := by
    intro L M h
    apply Subtype.ext
    exact (hfline L).symm.trans ((congrArg (fun q => line[ℝ, p, q]) h).trans (hfline M))
  let D : Finset ℝ² := Finset.univ.image f
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hq
    exact hfS L
  · dsimp only [D]
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  · intro q hq
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨hfne L, ?_⟩
    have hswap : line[ℝ, f L, p] = line[ℝ, p, f L] :=
      congrArg (affineSpan ℝ) (Set.pair_comm (f L) p)
    rw [hswap, hfline L]
    exact (hA L L.property).2
  · intro q hq r hr hline
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hr
    have hLM : L = M :=
      Subtype.ext ((hfline L).symm.trans (hline.trans (hfline M)))
    exact congrArg f hLM

/-- The five-point cap bounds every secant, including a degenerate one. -/
theorem side_cap (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (q1 q2 : ℝ²) : (S.filter (fun x => x ∈ line[ℝ, q1, q2])).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨U, hU, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun x => x ∈ line[ℝ, q1, q2])).card by omega)
  apply hcap (U : Set ℝ²)
    (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨q1, q2 -ᵥ q1, ?_⟩
  intro x hx
  have hl : x ∈ line[ℝ, q1, q2] := (Finset.mem_filter.mp (hU hx)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, ht.symm.trans (AffineMap.lineMap_apply q1 q2 t)⟩

/-- Distinct nondegenerate rays keep their common vertex off the opposite side. -/
theorem not_mem_line_of_distinct_rays {p q1 q2 : ℝ²}
    (hp1 : p ≠ q1) (hp2 : p ≠ q2)
    (hne : line[ℝ, p, q1] ≠ line[ℝ, p, q2]) : p ∉ line[ℝ, q1, q2] := by
  intro hp
  have h1 : line[ℝ, p, q1] = line[ℝ, q1, q2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp (left_mem_affineSpan_pair ℝ q1 q2) hp1
  have h2 : line[ℝ, p, q2] = line[ℝ, q1, q2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp (right_mem_affineSpan_pair ℝ q1 q2) hp2
  exact hne (h1.trans h2.symm)

/-- A third point outside the line through two distinct points makes a triangle. -/
theorem not_collinear_of_not_mem_line {q1 q2 q3 : ℝ²}
    (hne : q1 ≠ q2) (hout : q3 ∉ line[ℝ, q1, q2]) :
    ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) := by
  intro hcol
  exact hout (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne)

end OMA.FocalGeometry

-- Scratch audits: omit these commands from a submission file.

namespace OMA.FocalCounting

open scoped BigOperators Classical

theorem sum_card_rows_eq_sum_card_fibers {α β : Type*}
    (T : Finset α) (Q : Finset β) (R : α → β → Prop) :
    (∑ p ∈ T, (Q.filter (fun q => R p q)).card) =
      ∑ q ∈ Q, (T.filter (fun p => R p q)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

theorem exists_large_fiber {α β : Type*}
    (T : Finset α) (Q : Finset β) (R : α → β → Prop) (hQ : Q.Nonempty) :
    ∃ q ∈ Q, (∑ p ∈ T, (Q.filter (fun q => R p q)).card) ≤
      Q.card * (T.filter (fun p => R p q)).card := by
  obtain ⟨q, hq, hmax⟩ := Q.exists_max_image
    (fun q => (T.filter (fun p => R p q)).card) hQ
  refine ⟨q, hq, ?_⟩
  calc
    _ = ∑ q ∈ Q, (T.filter (fun p => R p q)).card :=
      sum_card_rows_eq_sum_card_fibers T Q R
    _ ≤ ∑ _ ∈ Q, (T.filter (fun p => R p q)).card := Finset.sum_le_sum hmax
    _ = _ := by simp

theorem exists_large_fiber_of_row_lower_bound {α β : Type*}
    (T : Finset α) (Q : Finset β) (R : α → β → Prop) (hQ : Q.Nonempty)
    (m : ℕ) (hrow : ∀ p ∈ T, m ≤ (Q.filter (fun q => R p q)).card) :
    ∃ q ∈ Q, m * T.card ≤ Q.card * (T.filter (fun p => R p q)).card := by
  obtain ⟨q, hq, h⟩ := exists_large_fiber T Q R hQ
  refine ⟨q, hq, le_trans ?_ h⟩
  calc
    m * T.card = ∑ _ ∈ T, m := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum hrow

theorem exists_large_fiber_of_real_row_lower_bound {α β : Type*}
    (T : Finset α) (Q : Finset β) (R : α → β → Prop) (hQ : Q.Nonempty)
    (c : ℝ) (hrow : ∀ p ∈ T, c ≤ ((Q.filter (fun q => R p q)).card : ℝ)) :
    ∃ q ∈ Q, c * T.card ≤ (Q.card : ℝ) * (T.filter (fun p => R p q)).card := by
  obtain ⟨q, hq, h⟩ := exists_large_fiber T Q R hQ
  refine ⟨q, hq, ?_⟩
  have hcast : (∑ p ∈ T, ((Q.filter (fun q => R p q)).card : ℝ)) ≤
      (Q.card : ℝ) * (T.filter (fun p => R p q)).card := by
    exact_mod_cast h
  calc
    c * T.card = ∑ _ ∈ T, c := by simp [mul_comm]
    _ ≤ ∑ p ∈ T, ((Q.filter (fun q => R p q)).card : ℝ) :=
      Finset.sum_le_sum hrow
    _ ≤ _ := hcast

theorem card_product_filter_eq_sum_rows {α β : Type*}
    (T : Finset α) (Q : Finset β) (R : α → β → Prop) :
    ((T ×ˢ Q).filter (fun e => R e.1 e.2)).card =
      ∑ p ∈ T, (Q.filter (fun q => R p q)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_product]

noncomputable def goodTriples {α : Type*} (D : Finset α)
    (bad : α → α → Finset α) : Finset (α × α × α) :=
  (D ×ˢ (D ×ˢ D)).filter (fun e => e.1 ≠ e.2.1 ∧ e.2.2 ∉ bad e.1 e.2.1)

theorem card_goodTriples_eq_sum {α : Type*} (D : Finset α)
    (bad : α → α → Finset α) :
    (goodTriples D bad).card = ∑ xy ∈ D.offDiag, (D \ bad xy.1 xy.2).card := by
  calc
    (goodTriples D bad).card =
        ((D.offDiag ×ˢ D).filter (fun e => e.2 ∉ bad e.1.1 e.1.2)).card := by
      apply Finset.card_bij (fun e _ => ((e.1, e.2.1), e.2.2))
      · intro e he
        obtain ⟨heD, hne, hbad⟩ := Finset.mem_filter.mp he
        obtain ⟨hx, hyz⟩ := Finset.mem_product.mp heD
        obtain ⟨hy, hz⟩ := Finset.mem_product.mp hyz
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, hz⟩, hbad⟩
      · intro e _ f _ hef
        exact Prod.ext (congrArg (fun e => e.1.1) hef)
          (Prod.ext (congrArg (fun e => e.1.2) hef) (congrArg (fun e => e.2) hef))
      · intro e he
        obtain ⟨heD, hbad⟩ := Finset.mem_filter.mp he
        obtain ⟨hxy, hz⟩ := Finset.mem_product.mp heD
        obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
        refine ⟨(e.1.1, e.1.2, e.2), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hx, Finset.mem_product.mpr ⟨hy, hz⟩⟩, hne, hbad⟩
    _ = ∑ xy ∈ D.offDiag, (D \ bad xy.1 xy.2).card := by
      simp_rw [Finset.card_eq_sum_ones, Finset.sdiff_eq_filter, Finset.sum_filter]
      rw [Finset.sum_product]

theorem card_goodTriples_lower_bound {α : Type*} (D : Finset α)
    (bad : α → α → Finset α) (k : ℕ)
    (hbad : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → (bad x y).card ≤ k) :
    D.card * (D.card - 1) * (D.card - k) ≤ (goodTriples D bad).card := by
  have hoff : D.offDiag.card = D.card * (D.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hrow (xy) (hxy : xy ∈ D.offDiag) :
      D.card - k ≤ (D \ bad xy.1 xy.2).card := by
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    calc
      D.card - k ≤ D.card - (bad xy.1 xy.2).card :=
        Nat.sub_le_sub_left (hbad xy.1 hx xy.2 hy hne) D.card
      _ ≤ _ := Finset.le_card_sdiff (bad xy.1 xy.2) D
  calc
    D.card * (D.card - 1) * (D.card - k) = D.offDiag.card * (D.card - k) := by rw [hoff]
    _ = ∑ _ ∈ D.offDiag, (D.card - k) := by simp
    _ ≤ ∑ xy ∈ D.offDiag, (D \ bad xy.1 xy.2).card := Finset.sum_le_sum hrow
    _ = _ := (card_goodTriples_eq_sum D bad).symm

end OMA.FocalCounting

namespace OMA.FocalArithmetic

theorem triple_product_lower {x : ℝ} {d : ℕ} (hx : 8 ≤ x) (hd : x ≤ d) :
    x ^ 3 / 8 ≤ (d * (d - 1) * (d - 4) : ℕ) := by
  have hx0 : 0 ≤ x := by linarith
  have hd4 : 4 ≤ d := by
    have : (4 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have h1 : x / 2 ≤ (d - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  have h4 : x / 2 ≤ (d - 4 : ℕ) := by
    rw [Nat.cast_sub hd4]
    push_cast
    linarith
  have h0 : x / 2 ≤ (d : ℝ) := by linarith
  have hmul := mul_le_mul (mul_le_mul h0 h1 (by positivity) (by positivity)) h4
    (by positivity) (by positivity)
  push_cast
  nlinarith only [hmul]

theorem density_fiber_lower {τ n a b : ℝ} (hτ : 0 < τ) (hn : 0 < n)
    (hT : τ * n ≤ a) (hF : (τ * n) ^ 3 / 8 * a ≤ n ^ 3 * b) :
    τ ^ 4 / 8 * n ≤ b := by
  have ha : 0 ≤ (τ * n) ^ 3 / 8 := by positivity
  have hm := mul_le_mul_of_nonneg_left hT ha
  have hn3 : 0 < n ^ 3 := by positivity
  apply (mul_le_mul_iff_right₀ hn3).mp
  calc
    n ^ 3 * (τ ^ 4 / 8 * n) = (τ * n) ^ 3 / 8 * (τ * n) := by ring
    _ ≤ (τ * n) ^ 3 / 8 * a := hm
    _ ≤ n ^ 3 * b := hF

end OMA.FocalArithmetic
