import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Positive definite solutions of a matrix equation

Source: Suvrit, MathOverflow (2012).
https://mathoverflow.net/questions/104645
Credit: @AlfredMelson

This is the affirmative form of the question for positive matrix size and degree.
Over the real numbers, Matrix.PosDef includes symmetry and strict positivity.
Uniqueness is among positive definite solutions. The coefficients need not commute.
-/

namespace OMA.S_mo_104645

open scoped BigOperators

theorem main :
    ∀ d n : ℕ, 0 < d → 0 < n →
      ∀ C : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (C i).PosDef) →
        ∃! X : Matrix (Fin d) (Fin d) ℝ,
          X.PosDef ∧
            X ^ n = ∑ i : Fin n, (C i * X ^ (i : ℕ) + X ^ (i : ℕ) * C i) := by
  sorry

end OMA.S_mo_104645
