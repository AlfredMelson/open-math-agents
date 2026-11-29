import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Perm

/-!
# Non-adjacent permutations: the square-grid limit

Source: Bill Bradley, Non-adjacent permutations, MathOverflow (2024).
https://mathoverflow.net/questions/463479/non-adjacent-permutations
Credit: @AlfredMelson

The question defines ordered horizontal and vertical adjacencies on a rectangular grid.
A permutation is non-adjacent when it preserves no such adjacency in its original direction.
The conjectured square-grid probability tends to exp(-2). Coordinates do not wrap around.
The theorem concerns the explicit square-grid limit suggested in the question.
-/

namespace OMA.S_mo_463479

abbrev Cell (rows columns : ℕ) := Fin rows × Fin columns

/-- The second cell is immediately to the right of the first. -/
def Horizontal {rows columns : ℕ} (x y : Cell rows columns) : Prop :=
  x.1 = y.1 ∧ x.2.val + 1 = y.2.val

/-- The second cell is immediately below the first. -/
def Vertical {rows columns : ℕ} (x y : Cell rows columns) : Prop :=
  x.1.val + 1 = y.1.val ∧ x.2 = y.2

/-- No ordered horizontal or vertical adjacency is preserved by the permutation. -/
def NonAdjacent {rows columns : ℕ} (σ : Equiv.Perm (Cell rows columns)) : Prop :=
  ∀ x y,
    (Horizontal x y → ¬ Horizontal (σ x) (σ y)) ∧
    (Vertical x y → ¬ Vertical (σ x) (σ y))

/-- Uniform probability, counted over all permutations of the grid cells. -/
noncomputable def probability (rows columns : ℕ) : ℝ :=
  (Nat.card {σ : Equiv.Perm (Cell rows columns) // NonAdjacent σ} : ℝ) /
    (Nat.factorial (rows * columns) : ℝ)

open scoped Topology

/-- The explicit conjecture for positive square sizes 1, 2, 3, ... . -/
theorem main :
    Filter.Tendsto (fun n : ℕ => probability (n + 1) (n + 1))
      Filter.atTop (𝓝 (Real.exp (-2))) := by
  sorry

end OMA.S_mo_463479
