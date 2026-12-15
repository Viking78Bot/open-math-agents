import OMAReductions.R_GoldbachConjecture_goldbach_R7

/-!
# Proof of `GoldbachConjecture.goldbach.R7.H2`
-/

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R7.H2 := by
  intro N11 h_witness
  rcases h_witness with h_d1 | h_d2 | h_d3
  · rcases h_d1 with ⟨R_maj, E_I, E_II, hR, h_anti, h_le⟩
    have h_sq : (E_I + E_II) ^ 2 < R_maj ^ 2 := by
      have h_id : (E_I + E_II) ^ 2 = (E_I - E_II) ^ 2 + 4 * (E_I * E_II) := by ring
      linarith
    have h_lower : -R_maj < E_I + E_II := by
      by_contra h_not
      have h_neg : E_I + E_II ≤ -R_maj := by linarith
      have h_ge : R_maj ^ 2 ≤ (E_I + E_II) ^ 2 := by nlinarith
      linarith
    linarith
  · rcases h_d2 with ⟨g_Riem, E_needle, hg, h_bar, h_le⟩
    have h_sq : (6 * g_Riem - N11) ^ 2 < (6 * g_Riem) ^ 2 := by nlinarith
    by_contra h_not
    have h_nonpos : N11 ≤ 0 := by linarith
    have h_ge : (6 * g_Riem) ^ 2 ≤ (6 * g_Riem - N11) ^ 2 := by nlinarith
    linarith
  · rcases h_d3 with ⟨N_Chen, Plane_sigma, R_z, h_gap, h_le⟩
    linarith
