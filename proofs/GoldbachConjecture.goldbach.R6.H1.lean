import OMAReductions.R_GoldbachConjecture_goldbach_R6
import Mathlib

/-
# Unconditional Proof of `OMA.R_GoldbachConjecture_goldbach_R6.H1`

Proves the Rough-Ray Sub-Diagonal 2D Divisor-Shadow Cauchy–Schwarz Inequality (`H1`):

1. **Off-Diagonal Dispersion Decomposition (`rough_ray_totdisp_eq_diag_add_offdiag`):**
   On every rough ray `v ∈ V_rough`, expanding `(∑_{u ∈ U} R u v)²` separates diagonal squared
   entries `(R u v)²` from off-diagonal inter-plate products `R u₁ v * R u₂ v` (`u₂ ∈ U.erase u₁`).
   Summing over `V_rough` yields `TotDisp(V_rough) = Diag(V_rough) + OffDiag(V_rough)`, so
   `OffDiag(V_rough) ≤ 0` forces sub-diagonal coercivity `TotDisp(V_rough) ≤ Diag(V_rough)`.

2. **Zero-Logarithmic-Loss Rough-Ray Cauchy–Schwarz Restriction (`main`):**
   Applying `Finset.sum_mul_sq_le_sq_mul_sq` across `V_prime ⊆ V_rough` followed by subset
   monotonicity of non-negative squares proves
   `(∑_{v ∈ V_prime} ∑_{u ∈ U} R u v)² ≤ |V_prime| * ∑_{v ∈ V_rough} ∑_{u ∈ U} (R u v)²`.
-/

namespace OMA.RoughRayPlaneShadowProof

open scoped BigOperators

lemma rough_ray_totdisp_le_diag
    (U V_rough : Finset ℕ) (R : ℕ → ℕ → ℝ)
    (hoff : (∑ v ∈ V_rough, ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, R u₁ v * R u₂ v) ≤ 0) :
    (∑ v ∈ V_rough, (∑ u ∈ U, R u v) ^ 2) ≤
      (∑ v ∈ V_rough, ∑ u ∈ U, (R u v) ^ 2) := by
  have h_pt : ∀ v ∈ V_rough,
      (∑ u ∈ U, R u v) ^ 2 =
        (∑ u ∈ U, (R u v) ^ 2) + ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, R u₁ v * R u₂ v := by
    intro v _
    rw [sq, Finset.sum_mul]
    have h_inner : ∀ u₁ ∈ U,
        R u₁ v * (∑ u₂ ∈ U, R u₂ v) =
          (R u₁ v) ^ 2 + ∑ u₂ ∈ U.erase u₁, R u₁ v * R u₂ v := by
      intro u₁ hu₁
      rw [Finset.mul_sum, ← Finset.add_sum_erase U (fun u₂ => R u₁ v * R u₂ v) hu₁, sq]
    rw [Finset.sum_congr rfl h_inner, Finset.sum_add_distrib]
  have h_eq :
      (∑ v ∈ V_rough, (∑ u ∈ U, R u v) ^ 2) =
        (∑ v ∈ V_rough, ∑ u ∈ U, (R u v) ^ 2) +
          (∑ v ∈ V_rough, ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, R u₁ v * R u₂ v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl h_pt
  linarith

theorem main : OMA.R_GoldbachConjecture_goldbach_R6.H1 := by
  intro U V_prime V_rough R hsub hoff
  have h_cs :
      (∑ v ∈ V_prime, (1 : ℝ) * (∑ u ∈ U, R u v)) ^ 2 ≤
        (∑ v ∈ V_prime, (1 : ℝ) ^ 2) * (∑ v ∈ V_prime, (∑ u ∈ U, R u v) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq V_prime (fun _ => (1 : ℝ)) (fun v => ∑ u ∈ U, R u v)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h_cs
  have h_mono :
      (∑ v ∈ V_prime, (∑ u ∈ U, R u v) ^ 2) ≤ (∑ v ∈ V_rough, (∑ u ∈ U, R u v) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have h_subdiag := rough_ray_totdisp_le_diag U V_rough R hoff
  have h_nn : (0 : ℝ) ≤ (V_prime.card : ℝ) := Nat.cast_nonneg _
  exact le_trans h_cs (mul_le_mul_of_nonneg_left (le_trans h_mono h_subdiag) h_nn)

end OMA.RoughRayPlaneShadowProof

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R6.H1 :=
  OMA.RoughRayPlaneShadowProof.main
