import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1

/-! Cofinal finite families of prime triples give arbitrarily high cardinalities in the limsup. -/

open Filter Erdos979

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H2_R1.H1 := by
  intro h
  apply ENat.eq_top_iff_forall_ge.mpr
  intro M
  apply le_limsup_of_frequently_le'
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, T, hM, hT⟩ := h M N
  refine ⟨n, hn, ?_⟩
  have hsub : (↑T : Set (Multiset ℕ)) ⊆ solutionSet n 3 := fun P hP => hT P hP
  calc
    (M : ℕ∞) ≤ (T.card : ℕ∞) := by exact_mod_cast hM
    _ = (↑T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ (solutionSet n 3).encard := Set.encard_le_encard hsub
