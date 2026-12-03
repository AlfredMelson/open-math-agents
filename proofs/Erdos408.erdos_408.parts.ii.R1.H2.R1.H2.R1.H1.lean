import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1

-- The reduction and the factor 32 in this argument are due to @Oceanswave.
-- Lean formalization: @AlfredMelson.

private theorem extendVarianceBound {x y v m : ℝ} (hy : 16 ≤ y)
    (hyx : y ≤ x) (hxy : x ≤ y + 1) (he : Real.exp 2 ≤ y)
    (hm : 0 ≤ m) (hv : v * Real.log (Real.log y) ^ 5 ≤ m * Real.log y) :
    v ≤ (32 * m) * Real.log x / Real.log (Real.log x) ^ 5 := by
  have ypos : 0 < y := by linarith
  have logy : 2 ≤ Real.log y := (Real.le_log_iff_exp_le ypos).2 he
  have logs : Real.log y ≤ Real.log x := Real.log_le_log ypos hyx
  have poslogx : 0 < Real.log x := by linarith
  have posloglogx : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  apply (le_div_iff₀ (pow_pos posloglogx 5)).2
  by_cases hvpos : 0 ≤ v
  · have x_le : x ≤ y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
    have logx_le := Real.log_le_log (by linarith : 0 < x) x_le
    rw [Real.log_pow] at logx_le
    have H : Real.log x ≤ Real.log y ^ 2 := by
      calc
        Real.log x ≤ (2 : ℝ) * Real.log y := by simpa using logx_le
        _ ≤ Real.log y * Real.log y :=
          mul_le_mul_of_nonneg_right logy (by linarith)
        _ = Real.log y ^ 2 := (pow_two _).symm
    have H' := Real.log_le_log poslogx H
    rw [Real.log_pow] at H'
    have H₅ := pow_le_pow_left₀ posloglogx.le H' 5
    calc
      v * Real.log (Real.log x) ^ 5 ≤ v * ((2 : ℝ) * Real.log (Real.log y)) ^ 5 :=
        mul_le_mul_of_nonneg_left H₅ hvpos
      _ = 32 * (v * Real.log (Real.log y) ^ 5) := by ring
      _ ≤ 32 * (m * Real.log y) := by linarith
      _ ≤ (32 * m) * Real.log x := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logs hm) (by norm_num)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hvpos) (by positivity))
      (mul_nonneg (by positivity) poslogx.le)

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨M, N, hN, h⟩
  refine ⟨32 * (M : ℝ), Filter.eventually_atTop.2 ⟨max (N : ℝ) (Real.exp 2 + 1), ?_⟩⟩
  intro x hx
  have hNx : (N : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hex : Real.exp 2 + 1 ≤ x := (le_max_right _ _).trans hx
  have hNn : N ≤ ⌊x⌋₊ := Nat.le_floor hNx
  have hn : (16 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN.trans hNn
  have hnx := Nat.lt_floor_add_one x
  exact extendVarianceBound hn (Nat.floor_le ((Nat.cast_nonneg N).trans hNx)) hnx.le
    (by linarith) (Nat.cast_nonneg M) (h _ hNn)
