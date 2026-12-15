import OMAReductions.R_ERH_extended_riemann_hypothesis_R4
import Mathlib

/-
# Unconditional Proof of `OMA.R_ERH_extended_riemann_hypothesis_R4.H1`

Proves the complete Two-Anvil Archimedean Stirling Factorial Counterweight and Double-Sided
Lattice Covolume Self-Weight Cancellation Theorem (`H1`):

1. **Hyperbolic-Logarithm Lower Bound (`two_mul_le_log_div_of_abs_lt_one`):**
   Using calculus on `g(u) = log(1 + u) - log(1 - u) - 2u`, whose derivative on `[0, 1)` is
   `2u² / (1 - u²) ≥ 0`, establishes `2u ≤ log((1 + u) / (1 - u))` for all `u ∈ [0, 1)`.
2. **Telescoping Step (`log_succ_le_stirling_step`):**
   Evaluating at `u = 1 / (2k + 1)` yields `1 ≤ (k + 1/2) (log(k + 1) - log k)`, so the
   potential `F(k) = (k + 1/2) log k - k + 1` satisfies `log(k + 1) ≤ F(k + 1) - F(k)`.
3. **Sharp Finite Stirling Upper Bound (`log_factorial_le_stirling_upper`):**
   Induction / telescoping over `1 ≤ k < a` proves
     `log(a!) ≤ (a + 1/2) log a - a + 1`  for every `a ≥ 1`.
4. **Level-Prime Counterweight & Covolume Self-Weight Cancellation (`two_anvil_covolume_cancel`):**
   Combines the sharp Stirling bound, the level-prime valuation `-a log N_lvl`, and the Upper and
   Lower Covolume Anvils, canceling `a log a - a`, `ℓ_CS`, `m a (w_bar + G)`, and `n m h_step`
   identically.
-/

namespace OMA.TwoAnvilCovolumeProof

open Real

/-- The auxiliary function `g(u) = log(1 + u) - log(1 - u) - 2u` is non-negative on `[0, 1)`. -/
lemma hyperbolic_log_sub_two_mul_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 ≤ Real.log (1 + u) - Real.log (1 - u) - 2 * u := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g ((1 + x)⁻¹ + (1 - x)⁻¹ - 2) x := by
    intro x hx
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 hu1
    have h1px : 1 + x ≠ 0 := by linarith [hx.1]
    have h1mx : 1 - x ≠ 0 := by linarith
    have hd1 := (hasDerivAt_id x).const_add (1 : ℝ)
    have hd2 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hlog1 := hd1.log h1px
    have hlog2 := hd2.log h1mx
    have hlin := (hasDerivAt_id x).const_mul (2 : ℝ)
    have hsub := (hlog1.sub hlog2).sub hlin
    have hval : (1 : ℝ) / (1 + x) - (0 - 1) / (1 - x) - 2 * 1 =
        (1 + x)⁻¹ + (1 - x)⁻¹ - 2 := by
      field_simp [h1px, h1mx]
      ring
    rw [← hval]
    exact hsub
  have hcont : ContinuousOn g (Set.Icc 0 u) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ interior (Set.Icc (0 : ℝ) u),
      HasDerivWithinAt g ((1 + x)⁻¹ + (1 - x)⁻¹ - 2) (interior (Set.Icc 0 u)) x := by
    intro x hx
    exact (hderiv x (interior_subset hx)).hasDerivWithinAt
  have hnonneg_deriv : ∀ x ∈ interior (Set.Icc (0 : ℝ) u),
      0 ≤ (1 + x)⁻¹ + (1 - x)⁻¹ - 2 := by
    intro x hx
    have hmem := interior_subset hx
    have hx_lt1 : x < 1 := lt_of_le_of_lt hmem.2 hu1
    have h1px_pos : 0 < 1 + x := by linarith [hmem.1]
    have h1mx_pos : 0 < 1 - x := by linarith
    have hprod_pos : 0 < (1 + x) * (1 - x) := mul_pos h1px_pos h1mx_pos
    have hrew : (1 + x)⁻¹ + (1 - x)⁻¹ - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      field_simp [ne_of_gt h1px_pos, ne_of_gt h1mx_pos]
      ring
    rw [hrew]
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) (le_of_lt hprod_pos)
  have hmono : MonotoneOn g (Set.Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) u) hcont hdiff hnonneg_deriv
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 u := ⟨le_rfl, hu0⟩
  have hu_mem : u ∈ Set.Icc 0 u := ⟨hu0, le_rfl⟩
  have hle : g 0 ≤ g u := hmono h0_mem hu_mem hu0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- For every `k ≥ 1`, `1 ≤ (k + 1/2) * (log(k + 1) - log k)`. -/
lemma one_le_half_shift_mul_log_step {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) ≤ ((k : ℝ) + 1 / 2) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
  let u : ℝ := 1 / (2 * (k : ℝ) + 1)
  have hu0 : 0 ≤ u := div_nonneg zero_le_one (le_of_lt h2k1_pos)
  have hu1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one h2k1_pos]
    linarith
  have hg := hyperbolic_log_sub_two_mul_nonneg hu0 hu1
  have h1pu_pos : 0 < 1 + u := by linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  have h1pu : 1 + u = 2 * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    dsimp [u]
    field_simp [ne_of_gt h2k1_pos]
    ring
  have h1mu : 1 - u = 2 * (k : ℝ) / (2 * (k : ℝ) + 1) := by
    dsimp [u]
    field_simp [ne_of_gt h2k1_pos]
    ring
  have hquot : (1 + u) / (1 - u) = ((k : ℝ) + 1) / (k : ℝ) := by
    rw [h1pu, h1mu]
    field_simp [ne_of_gt h2k1_pos, ne_of_gt hk_pos]
  have hlog_diff :
      Real.log (1 + u) - Real.log (1 - u) = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
    rw [← Real.log_div (ne_of_gt h1pu_pos) (ne_of_gt h1mu_pos), hquot,
      Real.log_div (by linarith) (ne_of_gt hk_pos)]
  rw [hlog_diff] at hg
  have h2u : 2 * u = 1 / ((k : ℝ) + 1 / 2) := by
    dsimp [u]
    field_simp [ne_of_gt h2k1_pos]
  rw [h2u] at hg
  have hshift_pos : 0 < (k : ℝ) + 1 / 2 := by linarith
  have hdiv_le : 1 / ((k : ℝ) + 1 / 2) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv_le (le_of_lt hshift_pos)
  have hcancel : ((k : ℝ) + 1 / 2) * (1 / ((k : ℝ) + 1 / 2)) = 1 := by
    field_simp [ne_of_gt hshift_pos]
  linarith

/-- Sharp finite Stirling upper bound: `log(a!) ≤ (a + 1/2) log a - a + 1` for all `a ≥ 1`. -/
theorem log_factorial_le_stirling_upper :
    ∀ a : ℕ, 1 ≤ a →
      Real.log (Nat.factorial a : ℝ) ≤ ((a : ℝ) + 1 / 2) * Real.log (a : ℝ) - (a : ℝ) + 1 := by
  intro a ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have h1k : 1 ≤ 1 + k := by omega
    have hprev := ih h1k
    have hfact_pos : (0 : ℝ) < (Nat.factorial (1 + k) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (1 + k)
    have hsucc_pos : (0 : ℝ) < ((1 + k + 1 : ℕ) : ℝ) := by positivity
    have hfac_eq :
        (Nat.factorial (1 + (k + 1)) : ℝ) =
          ((1 + k + 1 : ℕ) : ℝ) * (Nat.factorial (1 + k) : ℝ) := by
      have hn : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [hn, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac_eq, Real.log_mul (ne_of_gt hsucc_pos) (ne_of_gt hfact_pos)]
    have hstep := one_le_half_shift_mul_log_step (k := 1 + k) h1k
    have hcast1 : ((1 + k + 1 : ℕ) : ℝ) = ((1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((1 + (k + 1) : ℕ) : ℝ) = ((1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    nlinarith

/-- Complete proof of `H1`: cancels Stirling factorial growth, Chowla-Selberg shift, level-prime
valuation, and the two-plate lattice self-weight `m * h_step`. -/
theorem main : OMA.R_ERH_extended_riemann_hypothesis_R4.H1 := by
  intro a m N_lvl n V δ h_step w_bar G ell_CS L rem ha hm hN hn hδ hlvl hup hlow
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Nat.zero_le a)
  have hstirling := log_factorial_le_stirling_upper a ha
  -- Step 1: Jet-minus-ask per lift simplifies via Stirling, canceling `a log a - a` and `ell_CS`.
  have hjet_step :
      Real.log (Nat.factorial a : ℝ) + (a : ℝ) * (G - ell_CS) -
        (a : ℝ) * (Real.log (a : ℝ) - 1 - ell_CS - w_bar) ≤
      (a : ℝ) * (w_bar + G) + (1 + Real.log (a : ℝ) / 2) := by
    nlinarith
  have hjet_m :
      (m : ℝ) * (Real.log (Nat.factorial a : ℝ) + (a : ℝ) * (G - ell_CS) -
        (a : ℝ) * (Real.log (a : ℝ) - 1 - ell_CS - w_bar)) ≤
      (m : ℝ) * ((a : ℝ) * (w_bar + G) + (1 + Real.log (a : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hjet_step hm_nonneg
  -- Step 2: Level-prime counterweight `-a log N_lvl` cancels `m * a * (w_bar + G)`.
  have hlvl_mul :
      (a : ℝ) * ((m : ℝ) * (w_bar + G) - G) ≤ (a : ℝ) * Real.log (N_lvl : ℝ) :=
    mul_le_mul_of_nonneg_left hlvl ha_nonneg
  -- Step 3: Couple Upper Covolume Anvil and Lower Covolume Anvil (`V` and `n * m * h_step` cancel!).
  have hcombined :
      n * ((m : ℝ) * h_step - 3 * L) ≤
        n * ((m : ℝ) * h_step +
          (m : ℝ) * ((a : ℝ) * (w_bar + G) + (1 + Real.log (a : ℝ) / 2)) -
          (a : ℝ) * ((m : ℝ) * (w_bar + G) - G) - (m : ℝ) * rem + L) + 2 * δ := by
    have hinner :
        (m : ℝ) * h_step +
          (m : ℝ) * (Real.log (Nat.factorial a : ℝ) + (a : ℝ) * (G - ell_CS) -
            (a : ℝ) * (Real.log (a : ℝ) - 1 - ell_CS - w_bar)) -
          (a : ℝ) * Real.log (N_lvl : ℝ) - (m : ℝ) * rem + L ≤
        (m : ℝ) * h_step +
          (m : ℝ) * ((a : ℝ) * (w_bar + G) + (1 + Real.log (a : ℝ) / 2)) -
          (a : ℝ) * ((m : ℝ) * (w_bar + G) - G) - (m : ℝ) * rem + L := by
      linarith
    have hmul_n := mul_le_mul_of_nonneg_left hinner (le_of_lt hn)
    linarith
  -- Step 4: Divide by `n > 0`; `m * h_step` and `m * a * (w_bar + G)` cancel identically!
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hdiv :
      n * ((m : ℝ) * rem) ≤
        n * ((m : ℝ) * (1 + Real.log (a : ℝ) / 2) + (a : ℝ) * G + 4 * L) + 2 * δ := by
    nlinarith
  have hgoal_mul :
      (m : ℝ) * rem * n ≤
        ((m : ℝ) * (1 + Real.log (a : ℝ) / 2) + (a : ℝ) * G + 4 * L + 2 * δ / n) * n := by
    have h2 : (2 * δ / n) * n = 2 * δ := div_mul_cancel₀ (2 * δ) hn_ne
    nlinarith
  exact le_of_mul_le_mul_right hgoal_mul hn

end OMA.TwoAnvilCovolumeProof

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R4.H1 :=
  OMA.TwoAnvilCovolumeProof.main
