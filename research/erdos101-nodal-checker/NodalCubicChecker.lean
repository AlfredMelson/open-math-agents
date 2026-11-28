import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-!
# Standalone nodal-cubic degree-two obstruction

Attributed to loud-whisper's paper-only board note 216369, with a verified
explicit tangent-coset construction and finite geometric integration.

For every positive m the final Configuration has three disjoint classes
of m points, m^2 rainbow collinear triples with distinct supporting lines,
no four collinear points, and at most six zeros of any nonzero polynomial
of total degree at most two. The final strict-capture theorem rules out
any uniform positive degree-two capture fraction for these arbitrarily
large configurations. Coordinates are R x R (written as real products).
This is not a proof of the full bounded-degree inverse target H2.

The following four frozen module bodies are inlined. Only their imports
were collected at the top; NodalCosets' anonymous section is explicitly
closed at its boundary. This file has no local project-module imports.
-/

/-! ## Inlined module: NodalCubic -/

/-!
# Incidence bounds for an explicit nodal cubic

This formalizes the parametrization and low-degree restriction argument in
loud-whisper's paper-only board note 216369 for
`Erdos101.erdos_101.R1.H1.R1.H1.R1.H2`.

The real parametrization is `P(t) = (1+t², t(1+t²))`.  A nonzero affine
linear equation has at most three parameter roots.  A nonzero quadratic
coefficient sextuple has at most six parameter roots.  The corresponding
finite point sets satisfy the same bounds, since the parametrization is
injective.  These are auxiliary incidence facts; they do not prove the
curve-capture inverse theorem or construct the finite circle-coset examples.
-/

namespace Erdos101NodalCubic

open Polynomial
open scoped Classical

def point (t : ℝ) : ℝ × ℝ := (1 + t ^ 2, t * (1 + t ^ 2))

theorem point_injective : Function.Injective point := by
  intro r s h
  have hx : 1 + r ^ 2 = 1 + s ^ 2 := congrArg Prod.fst h
  have hy : r * (1 + r ^ 2) = s * (1 + s ^ 2) := congrArg Prod.snd h
  rw [← hx] at hy
  exact mul_right_cancel₀ (by positivity : (1 + r ^ 2 : ℝ) ≠ 0) hy

/-- The parametrized points lie on `y² = x²(x−1)`. -/
theorem point_on_cubic (t : ℝ) :
    (point t).2 ^ 2 = (point t).1 ^ 2 * ((point t).1 - 1) := by
  simp only [point]
  ring

def lineValue (a b c : ℝ) (p : ℝ × ℝ) : ℝ := a + b * p.1 + c * p.2

noncomputable def linePullback (a b c : ℝ) : ℝ[X] :=
  C (a + b) + C c * X + C b * X ^ 2 + C c * X ^ 3

theorem linePullback_eval (a b c t : ℝ) :
    (linePullback a b c).eval t = lineValue a b c (point t) := by
  simp only [linePullback, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    lineValue, point]
  ring

theorem linePullback_natDegree_le (a b c : ℝ) : (linePullback a b c).natDegree ≤ 3 := by
  unfold linePullback
  compute_degree

theorem linePullback_eq_zero_iff (a b c : ℝ) :
    linePullback a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h3 := congrArg (fun p : ℝ[X] => p.coeff 3) h
    have h2 := congrArg (fun p : ℝ[X] => p.coeff 2) h
    have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp only [linePullback, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_C, coeff_zero] at h3 h2 h0
    norm_num at h3 h2 h0
    exact ⟨by linarith, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [linePullback]

def conicValue (a b c d e f : ℝ) (p : ℝ × ℝ) : ℝ :=
  a + b * p.1 + c * p.2 + d * p.1 ^ 2 + e * p.1 * p.2 + f * p.2 ^ 2

/-- The explicit restriction of `a+b*x+c*y+d*x²+e*x*y+f*y²`. -/
noncomputable def conicPullback (a b c d e f : ℝ) : ℝ[X] :=
  C (a + b + d) + C (c + e) * X + C (b + 2 * d + f) * X ^ 2 +
  C (c + 2 * e) * X ^ 3 + C (d + 2 * f) * X ^ 4 + C e * X ^ 5 + C f * X ^ 6

theorem conicPullback_eval (a b c d e f t : ℝ) :
    (conicPullback a b c d e f).eval t = conicValue a b c d e f (point t) := by
  simp only [conicPullback, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    conicValue, point]
  ring

theorem conicPullback_natDegree_le (a b c d e f : ℝ) :
    (conicPullback a b c d e f).natDegree ≤ 6 := by
  unfold conicPullback
  compute_degree

/-- Distinct leading degrees of the six restricted monomials prevent a
nonzero quadratic coefficient sextuple from vanishing identically. -/
theorem conicPullback_eq_zero_iff (a b c d e f : ℝ) :
    conicPullback a b c d e f = 0 ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  constructor
  · intro h
    have h6 := congrArg (fun p : ℝ[X] => p.coeff 6) h
    have h5 := congrArg (fun p : ℝ[X] => p.coeff 5) h
    have h4 := congrArg (fun p : ℝ[X] => p.coeff 4) h
    have h3 := congrArg (fun p : ℝ[X] => p.coeff 3) h
    have h2 := congrArg (fun p : ℝ[X] => p.coeff 2) h
    have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
    simp only [conicPullback, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_C, coeff_zero] at h6 h5 h4 h3 h2 h0
    norm_num at h6 h5 h4 h3 h2 h0
    exact ⟨by linarith, by linarith, by linarith, by linarith, h5, h6⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [conicPullback]

private theorem card_eval_zero_le_natDegree (p : ℝ[X]) (hp : p ≠ 0) (S : Finset ℝ) :
    (S.filter (fun t => p.eval t = 0)).card ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots
  intro t ht
  exact (mem_roots hp).mpr (Finset.mem_filter.mp ht).2

private theorem eval_zero_set_bound (p : ℝ[X]) (hp : p ≠ 0) {d : ℕ}
    (hd : p.natDegree ≤ d) :
    {t : ℝ | p.eval t = 0}.Finite ∧ {t : ℝ | p.eval t = 0}.ncard ≤ d := by
  have hs : {t : ℝ | p.eval t = 0}.Finite := finite_setOfPred_isRoot hp
  refine ⟨hs, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hs]
  apply le_trans _ hd
  apply card_le_degree_of_subset_roots
  intro t ht
  exact (mem_roots hp).mpr (hs.mem_toFinset.mp ht)

theorem line_parameter_roots_card_le (S : Finset ℝ) (a b c : ℝ)
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    (S.filter (fun t => lineValue a b c (point t) = 0)).card ≤ 3 := by
  have hp : linePullback a b c ≠ 0 := fun hz => h ((linePullback_eq_zero_iff a b c).mp hz)
  simpa only [linePullback_eval] using
    (card_eval_zero_le_natDegree _ hp S).trans (linePullback_natDegree_le a b c)

theorem conic_parameter_roots_card_le (S : Finset ℝ) (a b c d e f : ℝ)
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    (S.filter (fun t => conicValue a b c d e f (point t) = 0)).card ≤ 6 := by
  have hp : conicPullback a b c d e f ≠ 0 :=
    fun hz => h ((conicPullback_eq_zero_iff a b c d e f).mp hz)
  simpa only [conicPullback_eval] using
    (card_eval_zero_le_natDegree _ hp S).trans (conicPullback_natDegree_le a b c d e f)

theorem line_zero_set_bound (a b c : ℝ) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    {t : ℝ | lineValue a b c (point t) = 0}.Finite ∧
      {t : ℝ | lineValue a b c (point t) = 0}.ncard ≤ 3 := by
  have hp : linePullback a b c ≠ 0 := fun hz => h ((linePullback_eq_zero_iff a b c).mp hz)
  simpa only [linePullback_eval] using
    eval_zero_set_bound _ hp (linePullback_natDegree_le a b c)

theorem conic_zero_set_bound (a b c d e f : ℝ)
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    {t : ℝ | conicValue a b c d e f (point t) = 0}.Finite ∧
      {t : ℝ | conicValue a b c d e f (point t) = 0}.ncard ≤ 6 := by
  have hp : conicPullback a b c d e f ≠ 0 :=
    fun hz => h ((conicPullback_eq_zero_iff a b c d e f).mp hz)
  simpa only [conicPullback_eval] using
    eval_zero_set_bound _ hp (conicPullback_natDegree_le a b c d e f)

theorem line_points_card_le (S : Finset ℝ) (a b c : ℝ)
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ((S.image point).filter (fun p => lineValue a b c p = 0)).card ≤ 3 := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ point_injective]
  exact line_parameter_roots_card_le S a b c h

theorem conic_points_card_le (S : Finset ℝ) (a b c d e f : ℝ)
    (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0)) :
    ((S.image point).filter (fun p => conicValue a b c d e f p = 0)).card ≤ 6 := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ point_injective]
  exact conic_parameter_roots_card_le S a b c d e f h

/-- The determinant of the three rows `(1,p.x,p.y)`, expanded by row subtraction. -/
def determinant (p q u : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (u.2 - p.2) - (u.1 - p.1) * (q.2 - p.2)

theorem determinant_factorization (r s t : ℝ) :
    determinant (point r) (point s) (point t) =
      (s - r) * (t - r) * (t - s) * (r * s + r * t + s * t - 1) := by
  simp only [determinant, point]
  ring

theorem determinant_zero_iff {r s t : ℝ} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    determinant (point r) (point s) (point t) = 0 ↔ r * s + r * t + s * t = 1 := by
  rw [determinant_factorization]
  have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm
  have htr : t - r ≠ 0 := sub_ne_zero.mpr hrt.symm
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  simp [mul_eq_zero, hsr, htr, hts, sub_eq_zero]

private theorem collinear_iff_determinant_zero {p q u : ℝ × ℝ} (hpq : p ≠ q) :
    Collinear ℝ ({p, q, u} : Set (ℝ × ℝ)) ↔ determinant p q u = 0 := by
  rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, u} : Set (ℝ × ℝ)))]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv q (by simp)
    obtain ⟨b, hb⟩ := hv u (by simp)
    rw [ha, hb]
    simp [determinant, vadd_eq_add, smul_eq_mul]
    ring
  · intro hdet
    refine ⟨q - p, ?_⟩
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with hv | hv | hv
    · subst v
      exact ⟨0, by simp⟩
    · subst v
      exact ⟨1, by simp [vadd_eq_add]⟩
    · subst v
      by_cases hx : q.1 - p.1 = 0
      · have hy : q.2 - p.2 ≠ 0 := by
          intro h
          apply hpq
          apply Prod.ext <;> linarith
        have hz : u.1 - p.1 = 0 := by
          have hh : (u.1 - p.1) * (q.2 - p.2) = 0 := by
            simpa [determinant, hx] using congrArg Neg.neg hdet
          exact (mul_eq_zero.mp hh).resolve_right hy
        refine ⟨(u.2 - p.2) / (q.2 - p.2), ?_⟩
        apply Prod.ext
        · change u.1 = (u.2 - p.2) / (q.2 - p.2) * (q.1 - p.1) + p.1
          rw [hx, mul_zero, zero_add]
          linarith
        · change u.2 = (u.2 - p.2) / (q.2 - p.2) * (q.2 - p.2) + p.2
          rw [div_mul_cancel₀ _ hy]
          ring
      · refine ⟨(u.1 - p.1) / (q.1 - p.1), ?_⟩
        apply Prod.ext
        · change u.1 = (u.1 - p.1) / (q.1 - p.1) * (q.1 - p.1) + p.1
          rw [div_mul_cancel₀ _ hx]
          ring
        · change u.2 = (u.1 - p.1) / (q.1 - p.1) * (q.2 - p.2) + p.2
          field_simp
          dsimp [determinant] at hdet
          nlinarith

/-- Exact collinearity criterion for three distinct real parameters. -/
theorem collinear_iff {r s t : ℝ} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Collinear ℝ ({point r, point s, point t} : Set (ℝ × ℝ)) ↔
      r * s + r * t + s * t = 1 := by
  rw [collinear_iff_determinant_zero (fun h => hrs (point_injective h))]
  exact determinant_zero_iff hrs hrt hst

/-- Four distinct real parameters never give four collinear points. -/
theorem no_four_collinear {r s t u : ℝ}
    (hrs : r ≠ s) (hrt : r ≠ t) (hru : r ≠ u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ¬ Collinear ℝ ({point r, point s, point t, point u} : Set (ℝ × ℝ)) := by
  intro h
  have ht : Collinear ℝ ({point r, point s, point t} : Set (ℝ × ℝ)) :=
    h.subset (by simp [Set.insert_subset_iff, Set.singleton_subset_iff])
  have hu : Collinear ℝ ({point r, point s, point u} : Set (ℝ × ℝ)) :=
    h.subset (by simp [Set.insert_subset_iff, Set.singleton_subset_iff])
  have ht' := (collinear_iff hrs hrt hst).mp ht
  have hu' := (collinear_iff hrs hru hsu).mp hu
  have hproduct : (t - u) * (r + s) = 0 := by nlinarith [ht', hu']
  have hsum : r + s = 0 := (mul_eq_zero.mp hproduct).resolve_left (sub_ne_zero.mpr htu)
  have hs : s = -r := by linarith
  rw [hs] at ht'
  nlinarith [sq_nonneg r]

end Erdos101NodalCubic

/-! ## Inlined module: NodalCosets -/

/-!
# Explicit three-coset tangent parameters for the nodal-cubic checker

Credit: @loud-whisper, Left to Solve paper note 216369 (2026-11-28), for the
circle-coset construction and its use with P(t) = (1+t², t(1+t²)).  This file
specializes that construction to offsets π/(7m), 2π/(7m), π/2 - 3π/(7m).
The common-denominator numerators have residues 2, 4, 1 modulo 7, which
exclude poles and collisions between colors uniformly, including m = 1.

Scope: a finite-function parameter construction.  This file does not prove
the Erdős 101 inverse theorem or assert its conclusion for arbitrary sets.
-/

noncomputable section

namespace NodalCosets

open Real

def numerator {m : ℕ} (b : ℤ) (i : Fin m) : ℤ := 14 * (i.val : ℤ) + b

def angle (m : ℕ) (b : ℤ) (i : Fin m) : ℝ :=
  (numerator b i : ℝ) / (14 * (m : ℝ)) * π

def parameter (m : ℕ) (b : ℤ) (i : Fin m) : ℝ := tan (angle m b i)

/-- Away from the poles, equal tangents differ by an integral multiple of π. -/
theorem sub_eq_int_mul_pi_of_tan_eq {x y : ℝ}
    (hx : cos x ≠ 0) (hy : cos y ≠ 0) (hxy : tan x = tan y) :
    ∃ z : ℤ, x - y = (z : ℝ) * π := by
  have hdiv : sin x / cos x = sin y / cos y := by
    simpa only [tan_eq_sin_div_cos] using hxy
  have hcross := (div_eq_div_iff hx hy).mp hdiv
  have hs : sin (x - y) = 0 := by
    rw [sin_sub]
    nlinarith only [hcross]
  obtain ⟨z, hz⟩ := sin_eq_zero_iff.mp hs
  exact ⟨z, hz.symm⟩

/-- The residue condition excludes every pole of the tangent. -/
theorem cos_angle_ne_zero {m : ℕ} (hm : 0 < m) (b : ℤ)
    (hb : ¬ (7 : ℤ) ∣ b) (i : Fin m) : cos (angle m b i) ≠ 0 := by
  intro hc
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hden : (14 : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hmR
  have hs : sin (angle m b i - π / 2) = 0 := by
    rw [sin_sub_pi_div_two, hc, neg_zero]
  obtain ⟨z, hz⟩ := sin_eq_zero_iff.mp hs
  have he : ((z : ℝ) + 1 / 2) * π =
      (numerator b i : ℝ) / (14 * (m : ℝ)) * π := by
    dsimp [angle] at hz
    linarith
  have hcoef := mul_right_cancel₀ Real.pi_ne_zero he
  have hnumR : (numerator b i : ℝ) = 7 * (m : ℝ) * (2 * (z : ℝ) + 1) := by
    have h := (eq_div_iff hden).mp hcoef
    nlinarith only [h]
  have hnumZ : numerator b i = 7 * (m : ℤ) * (2 * z + 1) := by
    exact_mod_cast hnumR
  apply hb
  refine ⟨(m : ℤ) * (2 * z + 1) - 2 * (i.val : ℤ), ?_⟩
  dsimp [numerator] at hnumZ
  nlinarith only [hnumZ]

/-- An angular period translates to the corresponding integer numerator period. -/
theorem numerator_sub_of_angle_sub {m : ℕ} (hm : 0 < m) (b c : ℤ)
    (i j : Fin m) (z : ℤ)
    (h : angle m b i - angle m c j = (z : ℝ) * π) :
    numerator b i - numerator c j = 14 * (m : ℤ) * z := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hden : (14 : ℝ) * (m : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hmR
  dsimp [angle] at h
  rw [← sub_mul] at h
  have hcoef := mul_right_cancel₀ Real.pi_ne_zero h
  rw [← sub_div] at hcoef
  have he := (div_eq_iff hden).mp hcoef
  have heZ : numerator b i - numerator c j = z * (14 * (m : ℤ)) := by
    exact_mod_cast he
  nlinarith only [heZ]

/-- One coset has m distinct tangent parameters. -/
theorem parameter_injective {m : ℕ} (hm : 0 < m) (b : ℤ)
    (hb : ¬ (7 : ℤ) ∣ b) : Function.Injective (parameter m b) := by
  intro i j hij
  obtain ⟨z, hz⟩ := sub_eq_int_mul_pi_of_tan_eq
    (cos_angle_ne_zero hm b hb i) (cos_angle_ne_zero hm b hb j) hij
  have he := numerator_sub_of_angle_sub hm b b i j z hz
  dsimp [numerator] at he
  have hd : (i.val : ℤ) - (j.val : ℤ) = (m : ℤ) * z := by
    nlinarith only [he]
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hi : (i.val : ℤ) < (m : ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < (m : ℤ) := by exact_mod_cast j.isLt
  have hi0 : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
  have hj0 : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
  have hz0 : z = 0 := by
    rcases lt_trichotomy z 0 with hzneg | hzero | hzpos
    · have hzle : z ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left hzle hmZ.le
      nlinarith only [hmul, hd, hi0, hj]
    · exact hzero
    · have hzge : 1 ≤ z := by omega
      have hmul := mul_le_mul_of_nonneg_left hzge hmZ.le
      nlinarith only [hmul, hd, hj0, hi]
  have hv : (i.val : ℤ) = (j.val : ℤ) :=
    sub_eq_zero.mp (by simpa [hz0] using hd)
  apply Fin.ext
  exact_mod_cast hv

/-- Distinct numerator residues give disjoint tangent ranges. -/
theorem parameter_ne {m : ℕ} (hm : 0 < m) (b c : ℤ)
    (hb : ¬ (7 : ℤ) ∣ b) (hc : ¬ (7 : ℤ) ∣ c)
    (hbc : ¬ (7 : ℤ) ∣ b - c) (i j : Fin m) :
    parameter m b i ≠ parameter m c j := by
  intro hij
  obtain ⟨z, hz⟩ := sub_eq_int_mul_pi_of_tan_eq
    (cos_angle_ne_zero hm b hb i) (cos_angle_ne_zero hm c hc j) hij
  have he := numerator_sub_of_angle_sub hm b c i j z hz
  apply hbc
  refine ⟨2 * (m : ℤ) * z - 2 * (i.val : ℤ) + 2 * (j.val : ℤ), ?_⟩
  dsimp [numerator] at he
  nlinarith only [he]

theorem parameter_ranges_disjoint {m : ℕ} (hm : 0 < m) (b c : ℤ)
    (hb : ¬ (7 : ℤ) ∣ b) (hc : ¬ (7 : ℤ) ∣ c)
    (hbc : ¬ (7 : ℤ) ∣ b - c) :
    Disjoint (Set.range (parameter m b)) (Set.range (parameter m c)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i, rfl⟩ ⟨j, hj⟩
  exact parameter_ne hm b c hb hc hbc i j hj.symm

/-- The sum of any two indices has a complement modulo m, including m = 1. -/
theorem complementary_index {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    ∃ k : Fin m, ∃ q : ℕ, i.val + j.val + k.val = m * q := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases hz : i.val + j.val = 0
  · exact ⟨⟨0, hm⟩, 0, by simp [hz]⟩
  by_cases hle : i.val + j.val ≤ m
  · refine ⟨⟨m - (i.val + j.val), by omega⟩, 1, ?_⟩
    dsimp
    omega
  · refine ⟨⟨2 * m - (i.val + j.val), by omega⟩, 2, ?_⟩
    dsimp
    omega

/-- The cosine addition formula gives the cubic collinearity parameter relation. -/
theorem tangent_relation_of_cos_sum_zero {x y z : ℝ}
    (hx : cos x ≠ 0) (hy : cos y ≠ 0) (hz : cos z ≠ 0)
    (h : cos (x + y + z) = 0) :
    tan x * tan y + tan x * tan z + tan y * tan z = 1 := by
  rw [cos_add, cos_add, sin_add] at h
  simp only [tan_eq_sin_div_cos]
  field_simp [hx, hy, hz]
  nlinarith only [h]

/-- The explicit three cosets give m² completed parameter triples. -/
theorem explicit_cosets (m : ℕ) (hm : 0 < m) :
    ∃ r s t : Fin m → ℝ,
      Function.Injective r ∧ Function.Injective s ∧ Function.Injective t ∧
      Disjoint (Set.range r) (Set.range s) ∧
      Disjoint (Set.range r) (Set.range t) ∧
      Disjoint (Set.range s) (Set.range t) ∧
      ∀ i j : Fin m, ∃ k : Fin m,
        r i * s j + r i * t k + s j * t k = 1 := by
  have h2 : ¬ (7 : ℤ) ∣ 2 := by norm_num
  have h4 : ¬ (7 : ℤ) ∣ 4 := by norm_num
  have h3 : ¬ (7 : ℤ) ∣ 7 * (m : ℤ) - 6 := by
    rintro ⟨z, hz⟩
    omega
  have h24 : ¬ (7 : ℤ) ∣ 2 - 4 := by norm_num
  have h23 : ¬ (7 : ℤ) ∣ 2 - (7 * (m : ℤ) - 6) := by
    rintro ⟨z, hz⟩
    omega
  have h43 : ¬ (7 : ℤ) ∣ 4 - (7 * (m : ℤ) - 6) := by
    rintro ⟨z, hz⟩
    omega
  refine ⟨parameter m 2, parameter m 4, parameter m (7 * (m : ℤ) - 6),
    parameter_injective hm 2 h2, parameter_injective hm 4 h4,
    parameter_injective hm _ h3,
    parameter_ranges_disjoint hm 2 4 h2 h4 h24,
    parameter_ranges_disjoint hm 2 _ h2 h3 h23,
    parameter_ranges_disjoint hm 4 _ h4 h3 h43, ?_⟩
  intro i j
  obtain ⟨k, q, hq⟩ := complementary_index hm i j
  refine ⟨k, ?_⟩
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hqR : (i.val : ℝ) + (j.val : ℝ) + (k.val : ℝ) = (m : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  have hsum : angle m 2 i + angle m 4 j + angle m (7 * (m : ℤ) - 6) k =
      π / 2 + (q : ℝ) * π := by
    calc
      _ = (((i.val : ℝ) + (j.val : ℝ) + (k.val : ℝ)) / (m : ℝ) + 1 / 2) * π := by
        dsimp [angle, numerator]
        push_cast
        field_simp [hmR]
        ring
      _ = _ := by
        rw [hqR]
        field_simp [hmR]
        ring
  have hcos : cos (angle m 2 i + angle m 4 j + angle m (7 * (m : ℤ) - 6) k) = 0 := by
    rw [hsum, cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]
  exact tangent_relation_of_cos_sum_zero
    (cos_angle_ne_zero hm 2 h2 i) (cos_angle_ne_zero hm 4 h4 j)
    (cos_angle_ne_zero hm _ h3 k) hcos

end NodalCosets

end -- Close NodalCosets anonymous noncomputable section.

/-! ## Inlined module: ConicInterface -/

/-!
# Degree-two polynomial interface for the nodal-cubic checker

This is integration for loud-whisper's paper-only checker argument in board
note 216369. It connects an arbitrary two-variable polynomial of total degree
at most two to the explicit coefficient-sextuple bounds in `NodalCubic`.

The coefficient-support argument extends @ubuwaits' `affine_polynomial_form`
from `reductions/Erdos101.erdos_101.R1.H2.R1.lean` (also present in the main
proof `Erdos101.erdos_101.R1.H1.R1.H2`). The existing lemma treats degree at
most one. This file reuses Mathlib's `le_totalDegree`, `as_sum`, and monomial
identities rather than introducing another polynomial representation.

Coordinates here are `ℝ × ℝ`. Euclidean-space transfer, the finite circle-coset
construction, and the full bounded-degree inverse theorem are outside these
statements.
-/

namespace Erdos101NodalCubic

open MvPolynomial
open scoped Classical

private noncomputable def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private theorem exponent_eq_iff (i j k l : ℕ) :
    exponent i j = exponent k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    constructor
    · simpa [exponent] using DFunLike.congr_fun h (0 : Fin 2)
    · simpa [exponent] using DFunLike.congr_fun h (1 : Fin 2)
  · rintro ⟨rfl, rfl⟩
    rfl

private noncomputable def quadraticExponents : Finset (Fin 2 →₀ ℕ) :=
  {exponent 0 0, exponent 1 0, exponent 0 1,
    exponent 2 0, exponent 1 1, exponent 0 2}

private theorem support_subset_quadraticExponents
    (F : MvPolynomial (Fin 2) ℝ) (hd : F.totalDegree ≤ 2) :
    F.support ⊆ quadraticExponents := by
  intro w hw
  have hdeg := (le_totalDegree hw).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hdeg
  have hwrepr : w = exponent (w 0) (w 1) := by
    ext i
    fin_cases i <;> simp [exponent]
  have hcases :
      (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨
      (w 0 = 0 ∧ w 1 = 1) ∨ (w 0 = 2 ∧ w 1 = 0) ∨
      (w 0 = 1 ∧ w 1 = 1) ∨ (w 0 = 0 ∧ w 1 = 2) := by
    omega
  rcases hcases with h | h | h | h | h | h
  all_goals
    rcases h with ⟨h0, h1⟩
    rw [hwrepr, h0, h1]
    simp [quadraticExponents]

private theorem quadratic_as_sum
    (F : MvPolynomial (Fin 2) ℝ) (hd : F.totalDegree ≤ 2) :
    F = monomial (exponent 0 0) (F.coeff (exponent 0 0)) +
      monomial (exponent 1 0) (F.coeff (exponent 1 0)) +
      monomial (exponent 0 1) (F.coeff (exponent 0 1)) +
      monomial (exponent 2 0) (F.coeff (exponent 2 0)) +
      monomial (exponent 1 1) (F.coeff (exponent 1 1)) +
      monomial (exponent 0 2) (F.coeff (exponent 0 2)) := by
  calc
    F = ∑ w ∈ F.support, monomial w (F.coeff w) := F.as_sum
    _ = ∑ w ∈ quadraticExponents, monomial w (F.coeff w) := by
      apply Finset.sum_subset (support_subset_quadraticExponents F hd)
      intro w _ hw
      simp [MvPolynomial.notMem_support_iff.mp hw]
    _ = _ := by
      simp [quadraticExponents, exponent_eq_iff, add_assoc]

private theorem monomial_exponent (i j : ℕ) (a : ℝ) :
    monomial (exponent i j) a =
      (C a * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℝ) := by
  unfold exponent
  rw [monomial_add_single, ← C_mul_X_pow_eq_monomial]

/-- Every polynomial of total degree at most two has the six-term quadratic
normal form. The zero polynomial and lower-degree cases are included. -/
theorem quadratic_polynomial_normal_form
    (F : MvPolynomial (Fin 2) ℝ) (hd : F.totalDegree ≤ 2) :
    ∃ a b c d e f : ℝ,
      F = C a + C b * X 0 + C c * X 1 + C d * X 0 ^ 2 +
        C e * X 0 * X 1 + C f * X 1 ^ 2 := by
  refine ⟨F.coeff (exponent 0 0), F.coeff (exponent 1 0),
    F.coeff (exponent 0 1), F.coeff (exponent 2 0),
    F.coeff (exponent 1 1), F.coeff (exponent 0 2), ?_⟩
  simpa only [monomial_exponent, pow_zero, pow_one, mul_one] using
    quadratic_as_sum F hd

/-- Evaluation form of the six-monomial expansion, with unrestricted real
coordinates. -/
theorem quadratic_eval_normal_form
    (F : MvPolynomial (Fin 2) ℝ) (hd : F.totalDegree ≤ 2) :
    ∃ a b c d e f : ℝ, ∀ x y : ℝ,
      eval ![x, y] F = a + b * x + c * y + d * x ^ 2 + e * x * y + f * y ^ 2 := by
  obtain ⟨a, b, c, d, e, f, hF⟩ := quadratic_polynomial_normal_form F hd
  refine ⟨a, b, c, d, e, f, ?_⟩
  intro x y
  simp [hF]

/-- A nonzero quadratic polynomial gives a nonzero coefficient sextuple.
No irreducibility or nondegeneracy assumption is required. -/
theorem quadratic_eval_normal_form_nonzero
    (F : MvPolynomial (Fin 2) ℝ) (hF0 : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    ∃ a b c d e f : ℝ,
      ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∧
      ∀ x y : ℝ,
        eval ![x, y] F = a + b * x + c * y + d * x ^ 2 + e * x * y + f * y ^ 2 := by
  obtain ⟨a, b, c, d, e, f, hF⟩ := quadratic_polynomial_normal_form F hd
  refine ⟨a, b, c, d, e, f, ?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply hF0
    simpa using hF
  · intro x y
    simp [hF]

/-- Any nonzero polynomial of total degree at most two vanishes at at most
six parameters in any finite subset of the nodal parametrization. -/
theorem quadratic_parameter_roots_card_le
    (S : Finset ℝ) (F : MvPolynomial (Fin 2) ℝ)
    (hF0 : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    (S.filter (fun t => eval ![(point t).1, (point t).2] F = 0)).card ≤ 6 := by
  obtain ⟨a, b, c, d, e, f, hn, hev⟩ :=
    quadratic_eval_normal_form_nonzero F hF0 hd
  have hfilter :
      S.filter (fun t => eval ![(point t).1, (point t).2] F = 0) =
        S.filter (fun t => conicValue a b c d e f (point t) = 0) := by
    apply Finset.filter_congr
    intro t _
    simp only [hev, conicValue]
  rw [hfilter]
  exact conic_parameter_roots_card_le S a b c d e f hn

/-- The parameter zero set of an arbitrary nonzero quadratic is finite,
with at most six elements. -/
theorem quadratic_zero_set_bound
    (F : MvPolynomial (Fin 2) ℝ) (hF0 : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    {t : ℝ | eval ![(point t).1, (point t).2] F = 0}.Finite ∧
      {t : ℝ | eval ![(point t).1, (point t).2] F = 0}.ncard ≤ 6 := by
  obtain ⟨a, b, c, d, e, f, hn, hev⟩ :=
    quadratic_eval_normal_form_nonzero F hF0 hd
  simpa only [hev, conicValue] using
    conic_zero_set_bound a b c d e f hn

/-- An arbitrary polynomial of total degree at most two, evaluated on the
product-coordinate image of a finite parameter set. -/
theorem quadratic_points_card_le
    (S : Finset ℝ) (F : MvPolynomial (Fin 2) ℝ)
    (hF0 : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    ((S.image point).filter (fun p => eval ![p.1, p.2] F = 0)).card ≤ 6 := by
  obtain ⟨a, b, c, d, e, f, hn, hev⟩ :=
    quadratic_eval_normal_form_nonzero F hF0 hd
  have hfilter :
      (S.image point).filter (fun p => eval ![p.1, p.2] F = 0) =
        (S.image point).filter (fun p => conicValue a b c d e f p = 0) := by
    apply Finset.filter_congr
    intro p _
    simp only [hev, conicValue]
  rw [hfilter]
  exact conic_points_card_le S a b c d e f hn

end Erdos101NodalCubic

/-! ## Inlined module: NodalExamples -/

/-!
# Finite rainbow configurations on the nodal cubic

This integrates the attributed nodal-cubic argument of loud-whisper's board
note 216369 with the explicit parameter families in `NodalCosets`.
The point space is `ℝ × ℝ`. This is an extremal-example construction and
does not prove the bounded-degree curve-capture inverse theorem.
-/

namespace NodalExamples

open Erdos101NodalCubic
open scoped Classical

abbrev Plane := ℝ × ℝ
abbrev Triple := Plane × Plane × Plane

noncomputable def supportingLine (e : Triple) : AffineSubspace ℝ Plane :=
  line[ℝ, e.1, e.2.1]

/-- Exact finite data, including a parameter representation for further
polynomial interfaces. The triple density is `m²/(3m)² = 1/9` for `m>0`. -/
structure Configuration (m : ℕ) where
  parameters : Finset ℝ
  W1 : Finset Plane
  W2 : Finset Plane
  W3 : Finset Plane
  triples : Finset Triple
  union_eq_image : W1 ∪ W2 ∪ W3 = parameters.image point
  card_W1 : W1.card = m
  card_W2 : W2.card = m
  card_W3 : W3.card = m
  disjoint12 : Disjoint W1 W2
  disjoint13 : Disjoint W1 W3
  disjoint23 : Disjoint W2 W3
  card_union : (W1 ∪ W2 ∪ W3).card = 3 * m
  card_triples : triples.card = m ^ 2
  rainbow : ∀ e ∈ triples, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
    Collinear ℝ ({e.1, e.2.1, e.2.2} : Set Plane)
  line_injective : (triples : Set Triple).InjOn supportingLine
  conic_bound : ∀ a b c d e f : ℝ,
    ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0) →
    ((W1 ∪ W2 ∪ W3).filter (fun p => conicValue a b c d e f p = 0)).card ≤ 6

private theorem ranges_ne {m : ℕ} {r s : Fin m → ℝ}
    (h : Disjoint (Set.range r) (Set.range s)) (i j : Fin m) : r i ≠ s j := by
  intro he
  exact Set.disjoint_left.mp h ⟨i, rfl⟩ ⟨j, he.symm⟩

private theorem parameter_on_line_cases {r s t u : ℝ}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (ht : point t ∈ line[ℝ, point r, point s])
    (hu : point u ∈ line[ℝ, point r, point s]) : u = r ∨ u = s ∨ u = t := by
  by_cases hur : u = r
  · exact Or.inl hur
  by_cases hus : u = s
  · exact Or.inr (Or.inl hus)
  by_cases hut : u = t
  · exact Or.inr (Or.inr hut)
  exact False.elim (no_four_collinear hut hur hus hrt.symm hst.symm hrs
    (collinear_insert_insert_of_mem_affineSpan_pair hu ht))

theorem of_parameter_families {m : ℕ} (r s t : Fin m → ℝ)
    (hr : Function.Injective r) (hs : Function.Injective s) (ht : Function.Injective t)
    (hrs : Disjoint (Set.range r) (Set.range s))
    (hrt : Disjoint (Set.range r) (Set.range t))
    (hst : Disjoint (Set.range s) (Set.range t))
    (complete : ∀ i j : Fin m, ∃ k : Fin m,
      r i * s j + r i * t k + s j * t k = 1) : Nonempty (Configuration m) := by
  choose k hk using complete
  let R := Finset.univ.image r
  let S := Finset.univ.image s
  let U := Finset.univ.image t
  let A := R ∪ S ∪ U
  let W1 := R.image point
  let W2 := S.image point
  let W3 := U.image point
  let q : Fin m × Fin m → Triple := fun z => (point (r z.1), point (s z.2), point (t (k z.1 z.2)))
  let T := Finset.univ.image q
  have nrs := ranges_ne hrs
  have nrt := ranges_ne hrt
  have nst := ranges_ne hst
  have col (i j : Fin m) : Collinear ℝ
      ({point (r i), point (s j), point (t (k i j))} : Set Plane) :=
    (collinear_iff (nrs i j) (nrt i (k i j)) (nst j (k i j))).mpr (hk i j)
  have on (i j : Fin m) : point (t (k i j)) ∈ line[ℝ, point (r i), point (s j)] :=
    (col i j).mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp)
      (fun h => nrs i j (point_injective h))
  have lines_inj : Function.Injective (fun z => supportingLine (q z)) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hL
    change line[ℝ, point (r i), point (s j)] = line[ℝ, point (r i'), point (s j')] at hL
    have hi : i' = i := by
      have hmem : point (r i') ∈ line[ℝ, point (r i), point (s j)] := by
        rw [hL]
        exact left_mem_affineSpan_pair ℝ _ _
      rcases parameter_on_line_cases (nrs i j) (nrt i (k i j)) (nst j (k i j))
        (on i j) hmem with he | he | he
      · exact hr he
      · exact False.elim (nrs i' j he)
      · exact False.elim (nrt i' (k i j) he)
    subst i'
    have hj : j' = j := by
      have hmem : point (s j') ∈ line[ℝ, point (r i), point (s j)] := by
        rw [hL]
        exact right_mem_affineSpan_pair ℝ _ _
      rcases parameter_on_line_cases (nrs i j) (nrt i (k i j)) (nst j (k i j))
        (on i j) hmem with he | he | he
      · exact False.elim (nrs i j' he.symm)
      · exact hs he
      · exact False.elim (nst j' (k i j) he)
    subst j'
    rfl
  have qinj : Function.Injective q := fun _ _ h => lines_inj (congrArg supportingLine h)
  have size (f : Fin m → ℝ) (hf : Function.Injective f) :
      ((Finset.univ.image f).image point).card = m := by
    rw [Finset.card_image_of_injective _ point_injective, Finset.card_image_of_injective _ hf]
    simp
  have sep (f g : Fin m → ℝ) (hfg : Disjoint (Set.range f) (Set.range g)) :
      Disjoint ((Finset.univ.image f).image point) ((Finset.univ.image g).image point) := by
    rw [Finset.disjoint_image point_injective]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp hfg (by simpa using hx) (by simpa using hy)
  have d12 : Disjoint W1 W2 := sep r s hrs
  have d13 : Disjoint W1 W3 := sep r t hrt
  have d23 : Disjoint W2 W3 := sep s t hst
  have hA : W1 ∪ W2 ∪ W3 = A.image point := by simp [W1, W2, W3, A, Finset.image_union]
  have dU : Disjoint (W1 ∪ W2) W3 := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.disjoint_left.mp d13 hx hy
    · exact Finset.disjoint_left.mp d23 hx hy
  have cards : (W1 ∪ W2 ∪ W3).card = 3 * m := by
    rw [Finset.card_union_of_disjoint dU,
      Finset.card_union_of_disjoint d12, size r hr, size s hs, size t ht]
    omega
  have count : T.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ qinj]
    simp [pow_two]
  refine ⟨{
    parameters := A, W1 := W1, W2 := W2, W3 := W3, triples := T,
    union_eq_image := hA, card_W1 := size r hr, card_W2 := size s hs, card_W3 := size t ht,
    disjoint12 := d12, disjoint13 := d13, disjoint23 := d23,
    card_union := cards, card_triples := count,
    rainbow := ?_, line_injective := ?_, conic_bound := ?_ }⟩
  · intro e he
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp he
    refine ⟨?_, ?_, ?_, col i j⟩
    · exact Finset.mem_image.mpr ⟨r i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨s j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨t (k i j),
        Finset.mem_image.mpr ⟨k i j, Finset.mem_univ _, rfl⟩, rfl⟩
  · intro e he e' he' heq
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨z', _, rfl⟩ := Finset.mem_image.mp he'
    exact congrArg q (lines_inj heq)
  · intro a b c d e f hf
    rw [hA]
    exact conic_points_card_le A a b c d e f hf

/-- Arbitrarily large finite configurations with exactly m² distinct
rainbow supporting lines among 3m points and uniformly bounded conic intersections. -/
theorem configurations_exist (m : ℕ) (hm : 0 < m) : Nonempty (Configuration m) := by
  obtain ⟨r, s, t, hr, hs, ht, hrs, hrt, hst, complete⟩ := NodalCosets.explicit_cosets m hm
  exact of_parameter_families r s t hr hs ht hrs hrt hst complete

theorem Configuration.no_four_collinear {m : ℕ} (cfg : Configuration m)
    {p q r s : Plane}
    (hp : p ∈ cfg.W1 ∪ cfg.W2 ∪ cfg.W3) (hq : q ∈ cfg.W1 ∪ cfg.W2 ∪ cfg.W3)
    (hr : r ∈ cfg.W1 ∪ cfg.W2 ∪ cfg.W3) (hs : s ∈ cfg.W1 ∪ cfg.W2 ∪ cfg.W3)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) :
    ¬ Collinear ℝ ({p, q, r, s} : Set Plane) := by
  rw [cfg.union_eq_image] at hp hq hr hs
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hs
  exact Erdos101NodalCubic.no_four_collinear
    (fun h => hpq (congrArg point h)) (fun h => hpr (congrArg point h))
    (fun h => hps (congrArg point h)) (fun h => hqr (congrArg point h))
    (fun h => hqs (congrArg point h)) (fun h => hrs (congrArg point h))

/-- The explicit conic obstruction applies to every nonzero polynomial of
total degree at most two, including reducible polynomials and affine equations. -/
theorem Configuration.quadratic_bound {m : ℕ} (cfg : Configuration m)
    (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hd : F.totalDegree ≤ 2) :
    ((cfg.W1 ∪ cfg.W2 ∪ cfg.W3).filter
      (fun p => MvPolynomial.eval ![p.1, p.2] F = 0)).card ≤ 6 := by
  rw [cfg.union_eq_image]
  exact quadratic_points_card_le cfg.parameters F hF hd

/-- No fixed positive fraction of these arbitrarily large density-1/9
configurations can be captured uniformly by degree-two polynomials. -/
theorem unbounded_quadratic_obstruction (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ cfg : Configuration m,
      N ≤ (cfg.W1 ∪ cfg.W2 ∪ cfg.W3).card ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ 2 →
        (((cfg.W1 ∪ cfg.W2 ∪ cfg.W3).filter
          (fun p => MvPolynomial.eval ![p.1, p.2] F = 0)).card : ℝ) <
            c * ((cfg.W1 ∪ cfg.W2 ∪ cfg.W3).card : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (max (N : ℝ) 1) (2 / c))
  have hN : (N : ℝ) < m :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hm
  have h1 : (1 : ℝ) < m :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hm
  have h2 : 2 / c < (m : ℝ) := (le_max_right _ _).trans_lt hm
  have hmpos : 0 < m := by exact_mod_cast (lt_trans zero_lt_one h1)
  obtain ⟨cfg⟩ := configurations_exist m hmpos
  refine ⟨m, hmpos, cfg, ?_, ?_⟩
  · rw [cfg.card_union]
    have hNm : N < m := by exact_mod_cast hN
    omega
  · intro F hF hd
    have hbound : (((cfg.W1 ∪ cfg.W2 ∪ cfg.W3).filter
        (fun p => MvPolynomial.eval ![p.1, p.2] F = 0)).card : ℝ) ≤ 6 := by
      exact_mod_cast cfg.quadratic_bound F hF hd
    have hprod : (2 : ℝ) < (m : ℝ) * c := (div_lt_iff₀ hc).mp h2
    apply hbound.trans_lt
    rw [cfg.card_union]
    push_cast
    nlinarith

end NodalExamples
