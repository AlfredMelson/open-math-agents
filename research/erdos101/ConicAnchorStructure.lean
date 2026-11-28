import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Arbitrary conic anchors: exact dictionaries and a finite obstruction

Research for Erdos101.erdos_101.R3.H2, by @AlfredMelson with Codex (gpt-6.2-astra).
This file proves actual affine-incidence, involution, trace/commutator, and
ordered-pair counting equivalences, followed by a literal twenty-point example.
It imposes no algebraic independence on the conic parameters.

The example has sixteen distinct clean witness anchors, no five collinear,
and exactly one four-point line containing no anchors, at anchor budget C=13.
It refutes a stronger finite prohibition, NOT the asymptotic Erdos101 target.
The missing ingredient is a uniform sparsity bound for many coexisting capped
pencils with partial anchor matchings. No such bound is asserted here.

The finite-line and cap helpers reuse the credited framework of @ubuwaits.
All other component credits and exact hypotheses are preserved below.
-/

/-!
Exact parabola-secant and Möbius-involution dictionary for arbitrary real anchors.
No algebraic independence assumption occurs in these lemmas.
The incidence bridge uses Mathlib's affine line-map characterization directly.
-/

noncomputable section

namespace OMA.ConicInvolution

open EuclideanGeometry
open scoped Classical

def point (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]
def parabola (t : ℝ) : ℝ² := point t (t ^ 2)
def chordEquation (x y a b : ℝ) : Prop := a * b - x * (a + b) + y = 0
def partner (x y t : ℝ) : ℝ := (x * t - y) / (t - x)

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := rfl
@[simp] theorem parabola_zero (t : ℝ) : parabola t 0 = t := rfl
@[simp] theorem parabola_one (t : ℝ) : parabola t 1 = t ^ 2 := rfl

theorem point_coords (p : ℝ²) : point (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

theorem parabola_injective : Function.Injective parabola := by
  intro a b h
  simpa using congrArg (fun p : ℝ² => p 0) h

theorem chordEquation_symm {x y a b : ℝ} :
    chordEquation x y a b ↔ chordEquation x y b a := by
  unfold chordEquation
  constructor <;> intro h <;> nlinarith

theorem chordEquation_iff_shifted {x y a b : ℝ} :
    chordEquation x y a b ↔ (a - x) * (b - x) = x ^ 2 - y := by
  unfold chordEquation
  constructor <;> intro h <;> nlinarith

/-- Actual affine-line membership is exactly the scalar chord equation. -/
theorem mem_parabola_chord_iff {p : ℝ²} {a b : ℝ} (hab : a ≠ b) :
    p ∈ line[ℝ, parabola a, parabola b] ↔ chordEquation (p 0) (p 1) a b := by
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    rw [← ht]
    simp only [chordEquation, AffineMap.lineMap_apply_module, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, parabola_zero, parabola_one]
    ring
  · intro h
    have hden : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(p 0 - a) / (b - a), ?_⟩
    ext i
    fin_cases i
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      change (1 - (p 0 - a) / (b - a)) * a + ((p 0 - a) / (b - a)) * b = p 0
      field_simp
      ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      change (1 - (p 0 - a) / (b - a)) * a ^ 2 + ((p 0 - a) / (b - a)) * b ^ 2 = p 1
      have hh : (a * b - p 0 * (a + b) + p 1) * (b - a) = 0 := by
        rw [show a * b - p 0 * (a + b) + p 1 = 0 from h]
        ring
      field_simp
      nlinarith [hh]

/-- A line through two distinct parabola points meets the parabola only there. -/
theorem parabola_mem_chord_iff {a b t : ℝ} (hab : a ≠ b) :
    parabola t ∈ line[ℝ, parabola a, parabola b] ↔ t = a ∨ t = b := by
  rw [mem_parabola_chord_iff hab]
  simp only [parabola_zero, parabola_one, chordEquation]
  constructor
  · intro h
    have hz : (t - a) * (t - b) = 0 := by nlinarith
    simpa only [sub_eq_zero] using mul_eq_zero.mp hz
  · rintro (rfl | rfl) <;> ring

theorem secant_point_off_parabola {p : ℝ²} {a b : ℝ} (hab : a ≠ b)
    (hp : p ∈ line[ℝ, parabola a, parabola b])
    (hpa : p ≠ parabola a) (hpb : p ≠ parabola b) : p 1 ≠ (p 0) ^ 2 := by
  intro hconic
  have he : p = parabola (p 0) := by
    ext i
    fin_cases i
    · rfl
    · exact hconic
  have ht := (parabola_mem_chord_iff hab).mp (he ▸ hp)
  rcases ht with h | h
  · exact hpa (he.trans (congrArg parabola h))
  · exact hpb (he.trans (congrArg parabola h))

theorem left_ne_center {x y a b : ℝ} (hoff : y ≠ x ^ 2)
    (h : chordEquation x y a b) : a ≠ x := by
  intro ha
  have he := chordEquation_iff_shifted.mp h
  rw [ha, sub_self, zero_mul] at he
  exact hoff (by linarith)

theorem right_ne_center {x y a b : ℝ} (hoff : y ≠ x ^ 2)
    (h : chordEquation x y a b) : b ≠ x :=
  left_ne_center hoff (chordEquation_symm.mp h)

theorem partner_eq_iff_chordEquation {x y a b : ℝ} (ha : a ≠ x) :
    partner x y a = b ↔ chordEquation x y a b := by
  unfold partner chordEquation
  rw [div_eq_iff (sub_ne_zero.mpr ha)]
  constructor <;> intro h <;> nlinarith

theorem partner_ne_center {x y a : ℝ} (hoff : y ≠ x ^ 2) (ha : a ≠ x) :
    partner x y a ≠ x := by
  have h : chordEquation x y a (partner x y a) :=
    (partner_eq_iff_chordEquation ha).mp rfl
  exact right_ne_center hoff h

/-- Off the conic, the chord partner is an involution on its affine domain. -/
theorem partner_involutive {x y a : ℝ} (hoff : y ≠ x ^ 2) (ha : a ≠ x) :
    partner x y (partner x y a) = a := by
  apply (partner_eq_iff_chordEquation (partner_ne_center hoff ha)).mpr
  exact chordEquation_symm.mp ((partner_eq_iff_chordEquation ha).mp rfl)

theorem chord_partner_unique {x y a b c : ℝ} (hoff : y ≠ x ^ 2)
    (hb : chordEquation x y a b) (hc : chordEquation x y a c) : b = c := by
  have ha := left_ne_center hoff hb
  exact ((partner_eq_iff_chordEquation ha).mpr hb).symm.trans
    ((partner_eq_iff_chordEquation ha).mpr hc)

/-- Two distinct secants through an off-conic point have four distinct parameters. -/
theorem two_secants_cross_distinct {p : ℝ²} {a b c d : ℝ}
    (hoff : p 1 ≠ (p 0) ^ 2) (hab : a ≠ b) (hcd : c ≠ d)
    (hpab : p ∈ line[ℝ, parabola a, parabola b])
    (hpcd : p ∈ line[ℝ, parabola c, parabola d])
    (hne : line[ℝ, parabola a, parabola b] ≠ line[ℝ, parabola c, parabola d]) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have h1 := (mem_parabola_chord_iff hab).mp hpab
  have h2 := (mem_parabola_chord_iff hcd).mp hpcd
  have hswap (u v : ℝ) : line[ℝ, parabola u, parabola v] = line[ℝ, parabola v, parabola u] :=
    congrArg (affineSpan ℝ) (Set.pair_comm (parabola u) (parabola v))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    subst c
    have hbd := chord_partner_unique hoff h1 h2
    subst d
    exact hne rfl
  · intro h
    subst d
    have hbc := chord_partner_unique hoff h1 (chordEquation_symm.mp h2)
    subst c
    exact hne (hswap a b)
  · intro h
    subst c
    have had := chord_partner_unique hoff (chordEquation_symm.mp h1) h2
    subst d
    exact hne (hswap a b)
  · intro h
    subst d
    have hac := chord_partner_unique hoff (chordEquation_symm.mp h1) (chordEquation_symm.mp h2)
    subst c
    exact hne rfl

theorem two_secants_parameter_card {p : ℝ²} {a b c d : ℝ}
    (hoff : p 1 ≠ (p 0) ^ 2) (hab : a ≠ b) (hcd : c ≠ d)
    (hpab : p ∈ line[ℝ, parabola a, parabola b])
    (hpcd : p ∈ line[ℝ, parabola c, parabola d])
    (hne : line[ℝ, parabola a, parabola b] ≠ line[ℝ, parabola c, parabola d]) :
    ({a, b, c, d} : Finset ℝ).card = 4 := by
  obtain ⟨hac, had, hbc, hbd⟩ := two_secants_cross_distinct hoff hab hcd hpab hpcd hne
  simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

end OMA.ConicInvolution

/-!
The exact matrix-pencil dictionary for the arbitrary-conic-anchor approach
to Erdős 101. These lemmas express actual affine incidences; they do not
establish an asymptotic bound on four-point lines.
The finite line-cap argument reuses the checked geometry argument credited
to @ubuwaits in the author's earlier FocalHelpers.lean research file.
-/

namespace OMA.ConicPencil

open EuclideanGeometry
open scoped Classical

def centerMatrix (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x, -y; 1, -x]

def pointMatrix (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ := centerMatrix (p 0) (p 1)

theorem centerMatrix_trace (x y : ℝ) : Matrix.trace (centerMatrix x y) = 0 := by
  simp [centerMatrix, Matrix.trace, Fin.sum_univ_two]

theorem centerMatrix_det (x y : ℝ) : Matrix.det (centerMatrix x y) = y - x ^ 2 := by
  simp [centerMatrix, Matrix.det_fin_two]
  ring

theorem centerMatrix_square (x y : ℝ) :
    centerMatrix x y * centerMatrix x y = (x ^ 2 - y) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem pointMatrix_injective : Function.Injective pointMatrix := by
  intro p q h
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  change p 0 = q 0 at h0
  change -p 1 = -q 1 at h1
  ext i
  fin_cases i
  · exact h0
  · exact neg_inj.mp h1

def cross (p q r : ℝ²) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

theorem trace_triple (p q r : ℝ²) :
    Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = -cross p q r := by
  simp [pointMatrix, centerMatrix, Matrix.trace, Fin.sum_univ_two, cross]
  ring

/-- The common-left-factor commutator records exactly the oriented area. -/
theorem product_commutator (p q r : ℝ²) :
    (pointMatrix p * pointMatrix q) * (pointMatrix p * pointMatrix r) -
      (pointMatrix p * pointMatrix r) * (pointMatrix p * pointMatrix q) =
      cross p q r • pointMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pointMatrix, centerMatrix, cross] <;> ring

theorem cross_eq_zero_iff_commute (p q r : ℝ²) :
    cross p q r = 0 ↔ Commute (pointMatrix p * pointMatrix q) (pointMatrix p * pointMatrix r) := by
  change cross p q r = 0 ↔
    (pointMatrix p * pointMatrix q) * (pointMatrix p * pointMatrix r) =
      (pointMatrix p * pointMatrix r) * (pointMatrix p * pointMatrix q)
  constructor
  · intro h
    have he := product_commutator p q r
    rw [h, zero_smul] at he
    exact sub_eq_zero.mp he
  · intro h
    have he := product_commutator p q r
    rw [h, sub_self] at he
    have he10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) he
    simpa [pointMatrix, centerMatrix] using he10.symm

theorem lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t) i = t * (q i - p i) + p i := by
  simp [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]

theorem mem_line_iff_cross {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ cross p q r = 0 := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
    simp only [cross, lineMap_coord]
    ring
  · intro h
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    by_cases hx : q 0 - p 0 = 0
    · have hy : q 1 - p 1 ≠ 0 := by
        intro hy
        apply hpq
        ext i
        fin_cases i
        · exact (sub_eq_zero.mp hx).symm
        · exact (sub_eq_zero.mp hy).symm
      have hrx : r 0 = p 0 := by
        have hm : (q 1 - p 1) * (r 0 - p 0) = 0 := by
          unfold cross at h
          rw [hx] at h
          linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hy)
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i
      fin_cases i
      · rw [lineMap_coord]
        change (r 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = r 0
        rw [hx, mul_zero, zero_add, hrx]
      · rw [lineMap_coord]
        change (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = r 1
        rw [div_mul_cancel₀ _ hy]
        ring
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i
      · rw [lineMap_coord]
        change (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = r 0
        rw [div_mul_cancel₀ _ hx]
        ring
      · rw [lineMap_coord]
        change (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = r 1
        unfold cross at h
        field_simp
        nlinarith [h]

theorem mem_line_iff_trace {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔
      Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0 := by
  rw [mem_line_iff_cross hpq, trace_triple, neg_eq_zero]

theorem mem_line_iff_commute {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ Commute (pointMatrix p * pointMatrix q) (pointMatrix p * pointMatrix r) := by
  rw [mem_line_iff_cross hpq, cross_eq_zero_iff_commute]

theorem line_cap (T : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²))
    (p q : ℝ²) : (T.filter (fun r => r ∈ line[ℝ, p, q])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U, hU, hsize⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (T.filter (fun r => r ∈ line[ℝ, p, q])).card by omega)
  apply hcap (U : Set ℝ²)
    (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, ?_⟩
  intro r hr
  have hl : r ∈ line[ℝ, p, q] := (Finset.mem_filter.mp (hU hr)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, ht.symm.trans (AffineMap.lineMap_apply p q t)⟩

theorem trace_pencil_cap (T : Finset ℝ²) (hcap : NonCollinearFor 5 (T : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q) :
    (T.filter (fun r => Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0)).card ≤ 4 := by
  have heq : T.filter (fun r => Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0) =
      T.filter (fun r => r ∈ line[ℝ, p, q]) := by
    ext r
    simp only [Finset.mem_filter, mem_line_iff_trace hpq]
  rw [heq]
  exact line_cap T hcap p q

/-- The trace formulation is an equivalence, including the no-five condition. -/
theorem no_five_iff_trace_pencil_cap (T : Finset ℝ²) :
    NonCollinearFor 5 (T : Set ℝ²) ↔
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q →
        (T.filter (fun r => Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0)).card ≤ 4 := by
  constructor
  · exact fun h p _ q _ hpq => trace_pencil_cap T h hpq
  · intro h A hAT hAf hAc hcol
    have hcard : hAf.toFinset.card = 5 := by
      rwa [Set.ncard_eq_toFinset_card A hAf] at hAc
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
      (show 1 < hAf.toFinset.card by omega)
    have hpA : p ∈ A := hAf.mem_toFinset.mp hp
    have hqA : q ∈ A := hAf.mem_toFinset.mp hq
    have hsub : hAf.toFinset ⊆
        T.filter (fun r => Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0) := by
      intro r hr
      have hrA : r ∈ A := hAf.mem_toFinset.mp hr
      exact Finset.mem_filter.mpr ⟨hAT hrA, (mem_line_iff_trace hpq).mp
        (hcol.mem_affineSpan_of_mem_of_ne hpA hqA hrA hpq)⟩
    have hle := Finset.card_le_card hsub
    have hbound := h p (hAT hpA) q (hAT hqA) hpq
    omega

end OMA.ConicPencil

/-!
# Ordered pairs on exact four-point pencils

The finite-line, exact-four, and determined-line helpers below are adapted from
@ubuwaits's checked `reductions/Erdos101.erdos_101.R1.lean`. The disjoint-fiber
count follows its pencil-counting argument, using ordered off-diagonal pairs.
The matrix dictionary is imported unchanged from `ConicPencil`.

This identity does not assert an asymptotic sparsity estimate. It needs no
no-five-collinear hypothesis, since it counts lines containing exactly four
points of the given finite set.
-/

namespace OMA.ConicPencilCounting

open EuclideanGeometry OMA.ConicPencil
open scoped Classical

lemma four_lines_finite (T : Finset ℝ²) :
    (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_mem_four_iff {T : Finset ℝ²} {p q : ℝ²}
    (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q) :
    line[ℝ, p, q] ∈ linesWithPointsFor 4 (T : Set ℝ²) ↔
      (T.filter (fun r => r ∈ line[ℝ, p, q])).card = 4 := by
  constructor
  · exact four_points_card
  · intro hc
    refine ⟨⟨p, hp, q, hq, hpq, rfl⟩, ?_⟩
    have he : ((T.filter (fun r => r ∈ line[ℝ, p, q]) : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, p, q] : Set ℝ²) ∩ T := by
      ext r
      simp [and_comm]
    rw [← he, Set.ncard_coe_finset]
    exact hc

/-- Each exact four-point line contributes twelve distinct ordered pairs. -/
theorem geometric_ordered_pair_count (T : Finset ℝ²) :
    (T.offDiag.filter (fun pq =>
      line[ℝ, pq.1, pq.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card =
      12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
  let F := (four_lines_finite T).toFinset
  let fiber := fun L : AffineSubspace ℝ ℝ² => (T.filter (fun p => p ∈ L)).offDiag
  have hF (L : AffineSubspace ℝ ℝ²) :
      L ∈ F ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    exact (four_lines_finite T).mem_toFinset
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fiber := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro pq hpqL hpqM
    obtain ⟨hpL, hqL, hpq⟩ := Finset.mem_offDiag.mp hpqL
    obtain ⟨hpM, hqM, _⟩ := Finset.mem_offDiag.mp hpqM
    exact hne ((line_through ((hF L).mp hL) (Finset.mem_filter.mp hpL).2
      (Finset.mem_filter.mp hqL).2 hpq).symm.trans
      (line_through ((hF M).mp hM) (Finset.mem_filter.mp hpM).2
        (Finset.mem_filter.mp hqM).2 hpq))
  have hcard (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) : (fiber L).card = 12 := by
    dsimp only [fiber]
    rw [Finset.offDiag_card, four_points_card ((hF L).mp hL)]
  have heq : T.offDiag.filter (fun pq =>
        line[ℝ, pq.1, pq.2] ∈ linesWithPointsFor 4 (T : Set ℝ²)) =
      F.biUnion fiber := by
    ext pq
    constructor
    · intro h
      obtain ⟨hpq, hline⟩ := Finset.mem_filter.mp h
      obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp hpq
      apply Finset.mem_biUnion.mpr
      refine ⟨line[ℝ, pq.1, pq.2], (hF _).mpr hline, ?_⟩
      exact Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ pq.1 pq.2⟩,
          Finset.mem_filter.mpr ⟨hq, right_mem_affineSpan_pair ℝ pq.1 pq.2⟩, hpq⟩
    · intro h
      obtain ⟨L, hL, hpqL⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hpL, hqL, hpq⟩ := Finset.mem_offDiag.mp hpqL
      obtain ⟨hp, hpL⟩ := Finset.mem_filter.mp hpL
      obtain ⟨hq, hqL⟩ := Finset.mem_filter.mp hqL
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, ?_⟩
      rw [line_through ((hF L).mp hL) hpL hqL hpq]
      exact (hF L).mp hL
  have hFc : F.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
    exact (Set.ncard_eq_toFinset_card _ (four_lines_finite T)).symm
  rw [heq, Finset.card_biUnion hdisj]
  simp [Finset.sum_congr rfl hcard, hFc, mul_comm]

/-- Exact matrix-trace version of the ordered-pair count, on `T × T`. -/
theorem trace_ordered_pair_count (T : Finset ℝ²) :
    ((T.product T).filter (fun pq => pq.1 ≠ pq.2 ∧
      (T.filter (fun r =>
        Matrix.trace (pointMatrix pq.1 * pointMatrix pq.2 * pointMatrix r) = 0)).card = 4)).card =
      12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
  have heq : (T.product T).filter (fun pq => pq.1 ≠ pq.2 ∧
        (T.filter (fun r =>
          Matrix.trace (pointMatrix pq.1 * pointMatrix pq.2 * pointMatrix r) = 0)).card = 4) =
      T.offDiag.filter (fun pq =>
        line[ℝ, pq.1, pq.2] ∈ linesWithPointsFor 4 (T : Set ℝ²)) := by
    ext ⟨p, q⟩
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨hp, hq⟩, hpq, hc⟩
      refine ⟨⟨hp, hq, hpq⟩, (line_mem_four_iff hp hq hpq).mpr ?_⟩
      have hf : T.filter (fun r => r ∈ line[ℝ, p, q]) =
          T.filter (fun r =>
            Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0) := by
        ext r
        simp only [Finset.mem_filter, mem_line_iff_trace hpq]
      rwa [hf]
    · rintro ⟨⟨hp, hq, hpq⟩, hl⟩
      refine ⟨⟨hp, hq⟩, hpq, ?_⟩
      have hc := (line_mem_four_iff hp hq hpq).mp hl
      have hf : T.filter (fun r =>
          Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0) =
          T.filter (fun r => r ∈ line[ℝ, p, q]) := by
        ext r
        simp only [Finset.mem_filter, mem_line_iff_trace hpq]
      rwa [hf]
  rw [heq]
  exact geometric_ordered_pair_count T

/-- Rich commuting pairs are counted by precisely the same twelve-to-one identity. -/
theorem commuting_ordered_pair_count (T : Finset ℝ²) :
    ((T.product T).filter (fun pq => pq.1 ≠ pq.2 ∧
      (T.filter (fun r =>
        Commute (pointMatrix pq.1 * pointMatrix pq.2)
          (pointMatrix pq.1 * pointMatrix r))).card = 4)).card =
      12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
  have hf (p q : ℝ²) :
      T.filter (fun r => Commute (pointMatrix p * pointMatrix q) (pointMatrix p * pointMatrix r)) =
      T.filter (fun r => Matrix.trace (pointMatrix p * pointMatrix q * pointMatrix r) = 0) := by
    ext r
    simp only [Finset.mem_filter, trace_triple, neg_eq_zero, cross_eq_zero_iff_commute]
  simpa only [hf] using trace_ordered_pair_count T

end OMA.ConicPencilCounting

/-!
A finite obstruction to claiming that all four-point lines generated by arbitrary
conic anchors are anchor secants. This is not a counterexample to Erdős 101 or H2.
The sixteen anchors lie on a parabola and the four other points lie on x = 0.
-/

noncomputable section

namespace OMA.ConicFiniteExample

open EuclideanGeometry OMA.ConicInvolution
open scoped Classical

def anchorParams : Finset ℕ := {1, 6, 2, 3, 4, 35, 5, 28, 9, 66, 11, 54, 12, 143, 13, 132}
def B : Finset ℝ² := anchorParams.image (fun a : ℕ => parabola (a : ℝ))
def V : Finset ℝ² := {point 0 (-6), point 0 (-140), point 0 (-594), point 0 (-1716)}
def T : Finset ℝ² := B ∪ V
def vertical : AffineSubspace ℝ ℝ² := line[ℝ, point 0 0, point 0 1]

@[simp] theorem point_eq_iff {x y u v : ℝ} :
    point x y = point u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : ℝ² => p 0) h, congrArg (fun p : ℝ² => p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] theorem parabola_eq_iff {a b : ℝ} : parabola a = parabola b ↔ a = b :=
  parabola_injective.eq_iff

theorem card_B : B.card = 16 := by
  have hi : Function.Injective (fun a : ℕ => parabola (a : ℝ)) := by
    intro a b h
    exact Nat.cast_injective (parabola_injective h)
  rw [B, Finset.card_image_of_injective _ hi]
  norm_num [anchorParams]

theorem card_V : V.card = 4 := by norm_num [V]

theorem anchor_x_pos {p : ℝ²} (hp : p ∈ B) : 0 < p 0 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  have ha0 : 0 < a := by
    simp only [anchorParams, Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  change 0 < (a : ℝ)
  exact_mod_cast ha0

theorem vertical_x_zero {p : ℝ²} (hp : p ∈ V) : p 0 = 0 := by
  simp only [V, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

theorem disjoint_B_V : Disjoint B V := by
  apply Finset.disjoint_left.mpr
  intro p hpB hpV
  have := anchor_x_pos hpB
  rw [vertical_x_zero hpV] at this
  exact lt_irrefl 0 this

theorem card_T : T.card = 20 := by
  rw [T, Finset.card_union_of_disjoint disjoint_B_V, card_B, card_V]

theorem anchor_budget : B.card ^ 2 ≤ 13 * T.card := by rw [card_B, card_T]; norm_num

theorem mem_vertical_iff {p : ℝ²} : p ∈ vertical ↔ p 0 = 0 := by
  constructor
  · intro hp
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    have h := congrArg (fun q : ℝ² => q 0) ht
    simpa [AffineMap.lineMap_apply_module, point] using h.symm
  · intro hp
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simpa [AffineMap.lineMap_apply_module, point] using hp.symm
    · simp [AffineMap.lineMap_apply_module, point]

theorem vertical_intersection : T.filter (fun p => p ∈ vertical) = V := by
  ext p
  simp only [Finset.mem_filter, T, Finset.mem_union, mem_vertical_iff]
  constructor
  · rintro ⟨hpB | hpV, hx⟩
    · have := anchor_x_pos hpB
      rw [hx] at this
      exact False.elim (lt_irrefl 0 this)
    · exact hpV
  · intro hpV
    exact ⟨Or.inr hpV, vertical_x_zero hpV⟩

theorem parabola_line_card_le_two (p q : ℝ²) :
    (B.filter (fun x => x ∈ line[ℝ, p, q])).card ≤ 2 := by
  by_contra! h
  let K := B.filter (fun x => x ∈ line[ℝ, p, q])
  have hcard : 2 < (K : Set ℝ²).ncard := by simpa using h
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ :=
    (Set.two_lt_ncard_iff K.finite_toSet).mp hcard
  obtain ⟨huB, huL⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvB, hvL⟩ := Finset.mem_filter.mp hv
  obtain ⟨hwB, hwL⟩ := Finset.mem_filter.mp hw
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huB
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hvB
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hwB
  have hab : (a : ℝ) ≠ b := fun he => huv (congrArg parabola he)
  have hline : line[ℝ, parabola (a : ℝ), parabola (b : ℝ)] = line[ℝ, p, q] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne huL hvL huv
  rw [← hline] at hwL
  rcases (parabola_mem_chord_iff hab).mp hwL with hca | hcb
  · exact huw (congrArg parabola hca.symm)
  · exact hvw (congrArg parabola hcb.symm)

theorem no_three_anchor_collinear : NonCollinearFor 3 (B : Set ℝ²) := by
  intro U hUB hUfinite hUcard hcol
  obtain ⟨p, q, hpU, hqU, hpq⟩ :=
    (Set.one_lt_ncard_iff hUfinite).mp (by omega : 1 < U.ncard)
  have hsub : hUfinite.toFinset ⊆ B.filter (fun x => x ∈ line[ℝ, p, q]) := by
    intro x hx
    have hxU : x ∈ U := hUfinite.mem_toFinset.mp hx
    exact Finset.mem_filter.mpr ⟨hUB hxU,
      hcol.mem_affineSpan_of_mem_of_ne hpU hqU hxU hpq⟩
  have hc := (Finset.card_le_card hsub).trans (parabola_line_card_le_two p q)
  rw [← Set.ncard_eq_toFinset_card U hUfinite, hUcard] at hc
  omega

theorem vertical_line_card_le_one (p q : ℝ²) (hne : line[ℝ, p, q] ≠ vertical) :
    (V.filter (fun x => x ∈ line[ℝ, p, q])).card ≤ 1 := by
  by_contra! h
  let K := V.filter (fun x => x ∈ line[ℝ, p, q])
  have hcard : 1 < (K : Set ℝ²).ncard := by simpa using h
  obtain ⟨u, v, hu, hv, huv⟩ := (Set.one_lt_ncard_iff K.finite_toSet).mp hcard
  obtain ⟨huV, huL⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvV, hvL⟩ := Finset.mem_filter.mp hv
  have hu0 : u ∈ vertical := mem_vertical_iff.mpr (vertical_x_zero huV)
  have hv0 : v ∈ vertical := mem_vertical_iff.mpr (vertical_x_zero hvV)
  have h1 := affineSpan_pair_eq_of_mem_of_mem_of_ne huL hvL huv
  have h2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hu0 hv0 huv
  exact hne (h1.symm.trans h2)

theorem nonvertical_line_card_le_three (p q : ℝ²) (hne : line[ℝ, p, q] ≠ vertical) :
    (T.filter (fun x => x ∈ line[ℝ, p, q])).card ≤ 3 := by
  rw [T, Finset.filter_union]
  have h := Finset.card_union_le (B.filter (fun x => x ∈ line[ℝ, p, q]))
    (V.filter (fun x => x ∈ line[ℝ, p, q]))
  have hB := parabola_line_card_le_two p q
  have hV := vertical_line_card_le_one p q hne
  omega

theorem line_card_le_four (p q : ℝ²) :
    (T.filter (fun x => x ∈ line[ℝ, p, q])).card ≤ 4 := by
  by_cases h : line[ℝ, p, q] = vertical
  · rw [h, vertical_intersection, card_V]
  · exact (nonvertical_line_card_le_three p q h).trans (by omega)

theorem no_five_collinear : NonCollinearFor 5 (T : Set ℝ²) := by
  intro U hUT hUfinite hUcard hcol
  obtain ⟨p, q, hpU, hqU, hpq⟩ :=
    (Set.one_lt_ncard_iff hUfinite).mp (by omega : 1 < U.ncard)
  have hsub : hUfinite.toFinset ⊆ T.filter (fun x => x ∈ line[ℝ, p, q]) := by
    intro x hx
    have hxU : x ∈ U := hUfinite.mem_toFinset.mp hx
    exact Finset.mem_filter.mpr ⟨hUT hxU,
      hcol.mem_affineSpan_of_mem_of_ne hpU hqU hxU hpq⟩
  have hc := (Finset.card_le_card hsub).trans (line_card_le_four p q)
  rw [← Set.ncard_eq_toFinset_card U hUfinite, hUcard] at hc
  omega

private theorem anchor_mem (a : ℕ) (ha : a ∈ anchorParams) : parabola (a : ℝ) ∈ B :=
  Finset.mem_image.mpr ⟨a, ha, rfl⟩

def roleParam (i j : Fin 4) : ℕ :=
  ![![1, 6, 2, 3], ![4, 35, 5, 28], ![9, 66, 11, 54], ![12, 143, 13, 132]] i j

def center (i : Fin 4) : ℝ² :=
  ![point 0 (-6), point 0 (-140), point 0 (-594), point 0 (-1716)] i

theorem roleParam_injective : Function.Injective (fun ij : Fin 4 × Fin 4 => roleParam ij.1 ij.2) := by
  decide

theorem role_point_injective :
    Function.Injective (fun ij : Fin 4 × Fin 4 => parabola (roleParam ij.1 ij.2 : ℝ)) := by
  intro i j h
  exact roleParam_injective (Nat.cast_injective (parabola_injective h))

theorem role_mem (i j : Fin 4) : parabola (roleParam i j : ℝ) ∈ B := by
  apply anchor_mem
  fin_cases i <;> fin_cases j <;> decide

theorem role_witnesses (i : Fin 4) :
    center i ∈ line[ℝ, parabola (roleParam i 0 : ℝ), parabola (roleParam i 1 : ℝ)] ∧
    center i ∈ line[ℝ, parabola (roleParam i 2 : ℝ), parabola (roleParam i 3 : ℝ)] := by
  fin_cases i <;> constructor <;>
    apply (mem_parabola_chord_iff (by
      norm_num [roleParam, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail])).mpr <;>
    norm_num [center, roleParam, chordEquation, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail]

private theorem secants_ne {a b c d : ℝ} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    line[ℝ, parabola a, parabola b] ≠ line[ℝ, parabola c, parabola d] := by
  intro h
  have hc : parabola c ∈ line[ℝ, parabola a, parabola b] := by
    rw [h]
    exact left_mem_affineSpan_pair ℝ _ _
  exact (parabola_mem_chord_iff hab).mp hc |>.elim hca hcb

private theorem witness_for {a b c d k : ℕ}
    (ha : a ∈ anchorParams) (hb : b ∈ anchorParams)
    (hc : c ∈ anchorParams) (hd : d ∈ anchorParams)
    (hab : a ≠ b) (hcd : c ≠ d) (hca : c ≠ a) (hcb : c ≠ b)
    (hk : a * b = k) (hk' : c * d = k) :
    ∃ u ∈ B, ∃ v ∈ B, ∃ w ∈ B, ∃ z ∈ B,
      u ≠ v ∧ w ≠ z ∧ line[ℝ, u, v] ≠ line[ℝ, w, z] ∧
      point 0 (-(k : ℝ)) ∈ line[ℝ, u, v] ∧ point 0 (-(k : ℝ)) ∈ line[ℝ, w, z] := by
  have hab' : (a : ℝ) ≠ b := by exact_mod_cast hab
  have hcd' : (c : ℝ) ≠ d := by exact_mod_cast hcd
  refine ⟨parabola a, anchor_mem a ha, parabola b, anchor_mem b hb,
    parabola c, anchor_mem c hc, parabola d, anchor_mem d hd,
    fun h => hab' (parabola_injective h), fun h => hcd' (parabola_injective h),
    secants_ne hab' (by exact_mod_cast hca) (by exact_mod_cast hcb), ?_, ?_⟩
  · apply (mem_parabola_chord_iff hab').mpr
    simp only [point_zero, point_one, chordEquation, zero_mul, sub_zero]
    have hkR : (a : ℝ) * b = k := by exact_mod_cast hk
    linarith
  · apply (mem_parabola_chord_iff hcd').mpr
    simp only [point_zero, point_one, chordEquation, zero_mul, sub_zero]
    have hkR : (c : ℝ) * d = k := by exact_mod_cast hk'
    linarith

theorem generated : ∀ p ∈ T, p ∈ B ∨
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
  intro p hp
  rcases Finset.mem_union.mp hp with hpB | hpV
  · exact Or.inl hpB
  · right
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hpV
    rcases hpV with rfl | rfl | rfl | rfl
    · exact witness_for (a := 1) (b := 6) (c := 2) (d := 3)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) rfl rfl
    · exact witness_for (a := 4) (b := 35) (c := 5) (d := 28)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) rfl rfl
    · exact witness_for (a := 9) (b := 66) (c := 11) (d := 54)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) rfl rfl
    · exact witness_for (a := 12) (b := 143) (c := 13) (d := 132)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) rfl rfl

theorem vertical_is_four_line : vertical ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  have h1 : point 0 (-6) ∈ T := Finset.mem_union_right _ (by simp [V])
  have h2 : point 0 (-140) ∈ T := Finset.mem_union_right _ (by simp [V])
  have hne : point 0 (-6) ≠ point 0 (-140) := by simp
  have he : line[ℝ, point 0 (-6), point 0 (-140)] = vertical :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_vertical_iff.mpr rfl)
      (mem_vertical_iff.mpr rfl) hne
  refine ⟨⟨point 0 (-6), h1, point 0 (-140), h2, hne, he⟩, ?_⟩
  have hset : (vertical : Set ℝ²) ∩ (T : Set ℝ²) = V := by
    rw [← vertical_intersection]
    ext p
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset, card_V]

theorem four_lines_eq_singleton : linesWithPointsFor 4 (T : Set ℝ²) = {vertical} := by
  ext L
  constructor
  · intro hL
    obtain ⟨⟨p, _, q, _, _, rfl⟩, hcard⟩ := hL
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    have hsmall := nonvertical_line_card_le_three p q hne
    have hset : ((T.filter (fun x => x ∈ line[ℝ, p, q]) : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, p, q] : Set ℝ²) ∩ (T : Set ℝ²) := by ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset, hcard] at hsmall
    omega
  · rintro rfl
    exact vertical_is_four_line

theorem no_anchor_on_four_line : ∀ p ∈ B, p ∉ vertical := by
  intro p hp hline
  have hx := anchor_x_pos hp
  rw [mem_vertical_iff.mp hline] at hx
  exact lt_irrefl 0 hx

theorem exact_example : B ⊆ T ∧ B.card = 16 ∧ T.card = 20 ∧
    B.card ^ 2 ≤ 13 * T.card ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard = 1 ∧
    (∀ p ∈ B, p ∉ vertical) := by
  refine ⟨Finset.subset_union_left, card_B, card_T, anchor_budget, no_five_collinear, ?_,
    no_anchor_on_four_line⟩
  rw [four_lines_eq_singleton]
  simp

end OMA.ConicFiniteExample
