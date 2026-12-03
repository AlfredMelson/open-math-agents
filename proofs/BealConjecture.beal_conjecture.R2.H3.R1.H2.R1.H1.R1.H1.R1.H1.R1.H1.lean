import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! The sign of a sum of two cubes agrees with that of the sum of their bases. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y z _ _ _ heq hsum
  apply (show Odd (5 : ℕ) by decide).pow_pos_iff.mp
  rw [← heq]
  have hxy : -x < y := by omega
  have hc := (show Odd (3 : ℕ) by decide).strictMono_pow hxy
  change (-x) ^ 3 < y ^ 3 at hc
  linarith
