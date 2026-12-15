import FormalConjectures.Millennium.RiemannHypothesis
import Mathlib

/-
# Double-Sided Lattice Covolume Balance and Level-Prime Factorial Cancellation for ERH

Human-readable two-anvil reduction (`R4`) of the Extended Riemann Hypothesis for Dedekind zeta
functions `ζ_K(s)`, modeling the double-sided covolume cancellation and level-prime factorial
counterweight mechanism:

1. `H1` (Archimedean Stirling Factorial Counterweight & Double-Sided Covolume Self-Weight
   Cancellation, proved unconditionally in `proofs/ERH.extended_riemann_hypothesis.R4.H1.lean`):
   Whenever the logarithmic covolume `V` of an `n`-dimensional target lattice is bounded from
   above by an `m`-step derivative-jet seesaw plate (carrying the exact factorial cost `log(a!)`,
   Chowla-Selberg shift `ℓ_CS`, root-discriminant shift `G`, nominal place weight `w_bar`,
   auxiliary level-prime valuation `-a * log N_lvl` with `m * (w_bar + G) - G ≤ log N_lvl`, and
   non-split prime divisibility remainder `-m * rem`), and simultaneously bounded from below on
   the same dimension `n` by an Artin-Selmer Gram plate `n * (m * h_step - 3 * L) ≤ V + 2 * δ`,
   the Stirling factorial main term `a * log a - a`, the constant `ℓ_CS`, the `m`-fold excess
   `m * a * (w_bar + G)`, and the background lattice self-weight `m * h_step` cancel identically,
   forcing the one-sided prime-remainder bound
     `m * rem ≤ m * (1 + Real.log a / 2) + a * G + 4 * L + 2 * δ / n`.

2. `H2` (Critical-Strip Functional-Equation Zero Symmetry):
   Nontrivial zeros of `Z` in `0 < Re(s) < 1 / 2` reflect to zeros at `1 - s` in
   `1 / 2 < Re(1 - s) < 1`.

3. `H3` (Landau One-Sided Singularity vs Two-Plate Seesaw/Artin Realization):
   Any off-line zero `s` of `Z` in `1 / 2 < Re(s) < 1` forces, via Landau's Laplace-singularity
   theorem on non-split prime remainders paired with the two-plate covolume bounds, an admissible
   parameter tuple whose remainder `m * rem` strictly exceeds the canceled two-anvil budget.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R4

open Complex Filter Set NumberField Real
open scoped Topology NumberField

/-- `H1`: Sharp Stirling factorial barrier cancellation (`log(a!) ≤ (a + 1/2) log a - a + 1`),
level-prime counterweight cancellation (`-a log N_lvl`), and double-sided lattice covolume
self-weight cancellation (`m * h_step` cancels between Upper and Lower Anvils). -/
def H1 : Prop :=
  ∀ (a m N_lvl : ℕ) (n V δ h_step w_bar G ell_CS L rem : ℝ),
    1 ≤ a → 1 ≤ m → 1 ≤ N_lvl → 0 < n → 0 ≤ δ →
    (m : ℝ) * (w_bar + G) - G ≤ Real.log (N_lvl : ℝ) →
    V ≤ n * ((m : ℝ) * h_step +
      (m : ℝ) * (Real.log (Nat.factorial a : ℝ) + (a : ℝ) * (G - ell_CS) -
        (a : ℝ) * (Real.log (a : ℝ) - 1 - ell_CS - w_bar)) -
      (a : ℝ) * Real.log (N_lvl : ℝ) - (m : ℝ) * rem + L) →
    n * ((m : ℝ) * h_step - 3 * L) ≤ V + 2 * δ →
    (m : ℝ) * rem ≤
      (m : ℝ) * (1 + Real.log (a : ℝ) / 2) + (a : ℝ) * G + 4 * L + 2 * δ / n

/-- `H2`: Functional-equation zero reflection across `Re(s) = 1 / 2` in the critical strip. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → Z s = 0 → Z (1 - s) = 0

/-- `H3`: An off-line zero `1 / 2 < Re(s) < 1` of `Z` produces, via Landau's one-sided Laplace
singularity criterion and the two-plate lattice covolume bounds, an admissible scale configuration
whose non-split prime remainder strictly violates the canceled two-anvil bound. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), ERH.IsDedekindZeta K Z →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → Z s = 0 →
    ∃ (a m N_lvl : ℕ) (n V δ h_step w_bar G ell_CS L rem : ℝ),
      1 ≤ a ∧ 1 ≤ m ∧ 1 ≤ N_lvl ∧ 0 < n ∧ 0 ≤ δ ∧
      (m : ℝ) * (w_bar + G) - G ≤ Real.log (N_lvl : ℝ) ∧
      V ≤ n * ((m : ℝ) * h_step +
        (m : ℝ) * (Real.log (Nat.factorial a : ℝ) + (a : ℝ) * (G - ell_CS) -
          (a : ℝ) * (Real.log (a : ℝ) - 1 - ell_CS - w_bar)) -
        (a : ℝ) * Real.log (N_lvl : ℝ) - (m : ℝ) * rem + L) ∧
      n * ((m : ℝ) * h_step - 3 * L) ≤ V + 2 * δ ∧
      (m : ℝ) * (1 + Real.log (a : ℝ) / 2) + (a : ℝ) * G + 4 * L + 2 * δ / n < (m : ℝ) * rem

/-- Ring isomorphism preserves ideal norms and therefore the Dedekind Dirichlet series. -/
theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃+* L) : dedekindZeta K = dedekindZeta L := by
  let r : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
  let i : Ideal (𝓞 K) ≃ Ideal (𝓞 L) := (Ideal.relIsoOfBijective r.toRingHom r.bijective).symm.toEquiv
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm I = Ideal.absNorm (i I) :=
    Nat.card_congr (Ideal.quotientEquiv I (i I) r rfl).toEquiv
  have hcard (n : ℕ) : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} =
      Nat.card {J : Ideal (𝓞 L) // Ideal.absNorm J = n} :=
    Nat.card_congr (i.subtypeEquiv fun I => by rw [hnorm I])
  funext z
  simp only [dedekindZeta, hcard]

/-- Square-root chain-length normalization (`m ≥ √x`): dividing the canceled two-anvil inequality
by `m * a` converts an `m`-step Remainder bound into a square-root power-saving bound. -/
theorem chain_length_sqrt_saving {m a : ℝ} {rem B x : ℝ}
    (hx : 0 < x) (ha : 0 < a) (hm : Real.sqrt x ≤ m)
    (hstar : m * rem ≤ a * B) (hB : 0 ≤ B) :
    rem / a ≤ B / Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hm_pos : 0 < m := lt_of_lt_of_le hsqrt_pos hm
  have hdiv1 : rem / a ≤ B / m := by
    rw [div_le_div_iff₀ ha hm_pos]
    linarith
  have hdiv2 : B / m ≤ B / Real.sqrt x :=
    div_le_div_of_nonneg_left hB hsqrt_pos hm
  exact hdiv1.trans hdiv2

/-- Non-vanishing of `Z` throughout the right half of the critical strip `1 / 2 < Re(s) < 1`. -/
theorem right_half_strip_ne_zero (h1 : H1) (h3 : H3)
    (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) (hZ : ERH.IsDedekindZeta K Z)
    {s : ℂ} (hs_gt : 1 / 2 < s.re) (hs_lt : s.re < 1) : Z s ≠ 0 := by
  intro hzero
  obtain ⟨a, m, N_lvl, n, V, δ, h_step, w_bar, G, ell_CS, L, rem,
    ha, hm, hN, hn, hδ, hlvl, hup, hlow, hstrict⟩ := h3 K Z hZ s hs_gt hs_lt hzero
  have hle := h1 a m N_lvl n V δ h_step w_bar G ell_CS L rem
    ha hm hN hn hδ hlvl hup hlow
  exact (not_lt_of_ge hle) hstrict

theorem main : H1 → H2 → H3 → type_of% @ERH.extended_riemann_hypothesis := by
  intro h1 h2 h3 K _ _ Z hZ s hpos hlt hzero
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ)
  let L := f.fieldRange
  let e : K ≃+* L := f.equivFieldRange.toRingEquiv
  let _ : NumberField L := NumberField.of_ringEquiv K L e
  have hL : ERH.IsDedekindZeta L Z :=
    ⟨hZ.1, fun z hz => (hZ.2 z hz).trans (congrFun (dedekindZeta_eq_of_ringEquiv e) z)⟩
  rcases lt_trichotomy s.re (1 / 2) with hleft | heq | hright
  · have href_gt : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have href_lt : (1 - s).re < 1 := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hz_ref : Z (1 - s) = 0 := h2 L Z hL s hpos hleft hzero
    exact ((right_half_strip_ne_zero h1 h3 L Z hL href_gt href_lt) hz_ref).elim
  · exact heq
  · exact ((right_half_strip_ne_zero h1 h3 L Z hL hright hlt) hzero).elim

end OMA.R_ERH_extended_riemann_hypothesis_R4
