import FormalConjectures.Wikipedia.GoldbachConjecture
import Mathlib

/-
# Cube-Root Zero-3-Prime Elimination and Rough-Ray 2D Divisor-Shadow Dispersion Reduction (`R6`)

Reduces Binary Goldbach (`GoldbachConjecture.goldbach`) for `n > 500` (with `2 < n ≤ 500`
discharged unconditionally inside the Lean kernel) via two exact number-theoretic and spectral steps:

1. **Cube-Root Zero-3-Prime Classification (proved unconditionally below):**
   For any `m ≥ 2` satisfying `m < (z + 1) ^ 3` and `z < m.minFac`, either `m` is prime or
   `m = u * v` is an exact Type-II semiprime (`u = m.minFac` prime, `v = m / u` prime, `z < u ≤ v`),
   because any composite cofactor `v` would satisfy `v ≥ (v.minFac)² ≥ u² ≥ (z + 1)²`, forcing
   `m = u * v ≥ (z + 1)³ > m`.

2. **`H1` (Rough-Ray Sub-Diagonal 2D Divisor-Shadow Cauchy–Schwarz Theorem, proved unconditionally
   in `proofs/GoldbachConjecture.goldbach.R6.H1.lean`):**
   Restricting Cauchy–Schwarz from all integers to rough rays `V_rough ⊇ V_prime` eliminates the
   `√(log n)` density overhead; whenever the inter-plate off-diagonal covariance on `V_rough` is
   non-positive, `(∑_{v ∈ V_prime} ∑_{u ∈ U} R u v)² ≤ |V_prime| * ∑_{v ∈ V_rough} ∑_{u ∈ U} (R u v)²`.

3. **`H2` (Rough-Ray 2D Divisor-Shadow Realization for Even `n > 500`):**
   Above `n > 500`, at a cube-root roughness threshold `z` (`2 ≤ z`, `n < (z + 1)³`), subtracting
   the 2D `(u, v)`-plane divisor shadow `H_sh` yields non-positive off-diagonal inter-plate
   covariance on `V_rough` and keeps the shadow main term plus rough-ray Cauchy–Schwarz fluctuation
   strictly below the `z`-rough shifted-prime count `S.card`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R6

open scoped BigOperators

private def smallPrimes23 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def checkDivs23 (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    if p * p > n then true
    else if n % p == 0 then false
    else checkDivs23 n ps

private def isPrime500 (n : ℕ) : Bool :=
  if n < 2 then false else checkDivs23 n smallPrimes23

private lemma smallPrimes23_spec :
    smallPrimes23.Pairwise (· ≤ ·) ∧
    (∀ p ∈ smallPrimes23, p.Prime) ∧
    (∀ p : ℕ, p < 29 → p.Prime → p ∈ smallPrimes23) := by
  decide

private lemma checkDivs23_sound (n : ℕ) (ps : List ℕ) (hsort : ps.Pairwise (· ≤ ·))
    (h : checkDivs23 n ps = true) : ∀ p ∈ ps, p * p ≤ n → ¬ p ∣ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have ⟨hp_le, hps_sort⟩ := List.pairwise_cons.mp hsort
    unfold checkDivs23 at h
    split_ifs at h with h1 h2
    · intro q hq hqle
      rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · have hpq : p ≤ q := hp_le q hq'
        have : p * p ≤ q * q := Nat.mul_le_mul hpq hpq
        omega
    · simp only [beq_iff_eq] at h2
      have hndvd : ¬ p ∣ n := fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
      intro q hq hqle
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hndvd
      · exact ih hps_sort h q hq' hqle

private lemma prime_of_isPrime500 {n : ℕ} (hn : n ≤ 500) (h : isPrime500 n = true) :
    n.Prime := by
  unfold isPrime500 at h
  split_ifs at h with hlt
  have hall := checkDivs23_sound n smallPrimes23 smallPrimes23_spec.1 h
  by_contra hnp
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hp_lt : p < 29 := by nlinarith
  have hpmem : p ∈ smallPrimes23 := smallPrimes23_spec.2.2 p hp_lt hp
  exact hall p hpmem (by nlinarith) hpdvd

private def hasGoldbach500 (n : ℕ) : Bool :=
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).any
    fun p => decide (p < n) && isPrime500 (n - p)

private lemma first15Primes_prime :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), p.Prime := by
  decide

private def checkEvenRange (lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | r + 1 => hasGoldbach500 (2 * lo) && checkEvenRange (lo + 1) r

private lemma checkEvenRange_sound (lo len : ℕ) (h : checkEvenRange lo len = true) :
    ∀ m : ℕ, lo ≤ m → m < lo + len → hasGoldbach500 (2 * m) = true := by
  induction len generalizing lo with
  | zero => intro m h1 h2; omega
  | succ r ih =>
    unfold checkEvenRange at h
    simp only [Bool.and_eq_true] at h
    intro m hm1 hm2
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

private lemma chk_1 : checkEvenRange 2 85 = true := by decide
private lemma chk_2 : checkEvenRange 87 85 = true := by decide
private lemma chk_3 : checkEvenRange 172 79 = true := by decide

/-- Kernel-verified Binary Goldbach on `2 < n ≤ 500`. -/
theorem finite_goldbach_le_500 (n : ℕ) (hn : 2 < n) (he : Even n) (hle : n ≤ 500) :
    ∃ p q, Prime p ∧ Prime q ∧ n = p + q := by
  obtain ⟨k, rfl⟩ := he
  have hk_eq : k + k = 2 * k := by omega
  rw [hk_eq] at hn hle ⊢
  have hgb : hasGoldbach500 (2 * k) = true := by
    by_cases hk1 : k < 87
    · exact checkEvenRange_sound 2 85 chk_1 k (by omega) (by omega)
    · by_cases hk2 : k < 172
      · exact checkEvenRange_sound 87 85 chk_2 k (by omega) (by omega)
      · exact checkEvenRange_sound 172 79 chk_3 k (by omega) (by omega)
  unfold hasGoldbach500 at hgb
  rw [List.any_eq_true] at hgb
  obtain ⟨p, hpmem, hp_ok⟩ := hgb
  rw [Bool.and_eq_true, decide_eq_true_eq] at hp_ok
  have hp_prime : p.Prime := first15Primes_prime p hpmem
  have hq_prime : (2 * k - p).Prime := prime_of_isPrime500 (by omega) hp_ok.2
  exact ⟨p, 2 * k - p, Nat.prime_iff.mp hp_prime, Nat.prime_iff.mp hq_prime, by omega⟩

/-- Exact Cube-Root Zero-3-Prime Semiprime Lemma: any non-prime `m ≥ 2` with `m < (z + 1) ^ 3`
    and `z < m.minFac` factors as `m = u * v` with `u = m.minFac` prime, `v = m / u` prime,
    and `z < u ≤ v`. -/
theorem cube_rough_nonprime_is_typeII_semiprime
    {m z : ℕ} (hm2 : 2 ≤ m) (hcube : m < (z + 1) ^ 3) (hrough : z < m.minFac)
    (hnp : ¬ m.Prime) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ z < m.minFac ∧
      m.minFac ≤ m / m.minFac ∧ m.minFac * (m / m.minFac) = m := by
  set u := m.minFac
  set v := m / u
  have hm1 : m ≠ 1 := by omega
  have hu_prime : u.Prime := Nat.minFac_prime hm1
  have hu_dvd : u ∣ m := Nat.minFac_dvd m
  have huv : u * v = m := Nat.mul_div_cancel' hu_dvd
  have hv_ne0 : v ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at huv
    omega
  have hv_ne1 : v ≠ 1 := by
    intro h1
    rw [h1, mul_one] at huv
    rw [← huv] at hnp
    exact hnp hu_prime
  have hv_ge2 : 2 ≤ v := by
    by_contra hlt2
    interval_cases v
    · exact hv_ne0 rfl
    · exact hv_ne1 rfl
  have hv_ne1' : v ≠ 1 := hv_ne1
  have hv_min_dvd_m : v.minFac ∣ m := dvd_trans (Nat.minFac_dvd v) (⟨u, by rw [← huv, mul_comm]⟩)
  have hu_le_vmin : u ≤ v.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hv_ne1').two_le hv_min_dvd_m
  have hvmin_le_v : v.minFac ≤ v := Nat.minFac_le (lt_of_lt_of_le (by norm_num) hv_ge2)
  have hu_le_v : u ≤ v := le_trans hu_le_vmin hvmin_le_v
  have hv_prime : v.Prime := by
    by_contra hv_np
    have hv_pos : 0 < v := lt_of_lt_of_le (by norm_num) hv_ge2
    have hv_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self hv_pos hv_np
    have hz1_u : z + 1 ≤ u := Nat.succ_le_of_lt hrough
    have hz1_vm : z + 1 ≤ v.minFac := le_trans hz1_u hu_le_vmin
    have hsq_le : (z + 1) * (z + 1) ≤ v := by
      have h1 : (z + 1) * (z + 1) ≤ v.minFac * v.minFac := Nat.mul_le_mul hz1_vm hz1_vm
      have h2 : v.minFac * v.minFac = v.minFac ^ 2 := by ring
      exact le_trans h1 (h2 ▸ hv_sq)
    have h3_le : (z + 1) * ((z + 1) * (z + 1)) ≤ u * v := Nat.mul_le_mul hz1_u hsq_le
    have hpow3 : (z + 1) ^ 3 = (z + 1) * ((z + 1) * (z + 1)) := by ring
    have hlt_uv : u * v < (z + 1) ^ 3 := by rwa [huv]
    linarith
  exact ⟨hu_prime, hv_prime, hrough, hu_le_v, huv⟩

/-- `H1`: Rough-Ray Sub-Diagonal 2D Divisor-Shadow Cauchy–Schwarz Inequality. -/
def H1 : Prop :=
  ∀ (U V_prime V_rough : Finset ℕ) (R : ℕ → ℕ → ℝ),
    V_prime ⊆ V_rough →
    (∑ v ∈ V_rough, ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, R u₁ v * R u₂ v) ≤ 0 →
    (∑ v ∈ V_prime, ∑ u ∈ U, R u v) ^ 2 ≤
      (V_prime.card : ℝ) * (∑ v ∈ V_rough, ∑ u ∈ U, (R u v) ^ 2)

/-- `H2`: Cube-Root Rough-Ray 2D Divisor-Shadow Realization for Even `n > 500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Even n →
    ∃ (z : ℕ) (U V_prime V_rough : Finset ℕ) (H_sh : ℕ → ℕ → ℝ),
      2 ≤ z ∧
      n < (z + 1) ^ 3 ∧
      V_prime ⊆ V_rough ∧
      (∀ u v : ℕ, u.Prime → v.Prime → z < u → u ≤ v → u * v ≤ n - 2 → (n - u * v).Prime →
        u ∈ U ∧ v ∈ V_prime) ∧
      (let R := fun u v =>
        (if u ≤ v ∧ u * v ≤ n - 2 ∧ (n - u * v).Prime then (1 : ℝ) else 0) - H_sh u v
       let S := (Finset.Icc 2 (n - 2)).filter (fun p => p.Prime ∧ z < (n - p).minFac)
       (∑ v ∈ V_rough, ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, R u₁ v * R u₂ v) ≤ 0 ∧
       (∑ v ∈ V_prime, ∑ u ∈ U, H_sh u v) < (S.card : ℝ) ∧
       (V_prime.card : ℝ) * (∑ v ∈ V_rough, ∑ u ∈ U, (R u v) ^ 2) <
         ((S.card : ℝ) - (∑ v ∈ V_prime, ∑ u ∈ U, H_sh u v)) ^ 2)

theorem main : H1 → H2 → type_of% @GoldbachConjecture.goldbach := by
  intro h1 h2 n hn he
  by_cases hsmall : n ≤ 500
  · exact finite_goldbach_le_500 n hn he hsmall
  · have hlarge : 500 < n := by omega
    by_contra hno
    obtain ⟨z, U, V_prime, V_rough, H_sh, hz2, hcube, hsub, hcov, hcond⟩ := h2 n hlarge he
    dsimp only at hcond
    obtain ⟨hoff, hlt_main, hlt_sq⟩ := hcond
    set S := (Finset.Icc 2 (n - 2)).filter (fun p => p.Prime ∧ z < (n - p).minFac)
    set ind : ℕ → ℕ → ℝ := fun u v =>
      if u ≤ v ∧ u * v ≤ n - 2 ∧ (n - u * v).Prime then (1 : ℝ) else 0
    set R : ℕ → ℕ → ℝ := fun u v => ind u v - H_sh u v
    -- Every `p ∈ S` must have `¬ (n - p).Prime`, hence maps injectively to `(v, u) ∈ V_prime ×ˢ U`
    -- where `ind u v = 1`.
    let φ : ℕ → ℕ × ℕ := fun p => ((n - p) / (n - p).minFac, (n - p).minFac)
    have hφ_maps : ∀ p ∈ S, φ p ∈ V_prime ×ˢ U ∧ ind (φ p).2 (φ p).1 = 1 := by
      intro p hpS
      have hp_mem := Finset.mem_filter.mp hpS
      have hp_icc := Finset.mem_Icc.mp hp_mem.1
      have hp_pr : p.Prime := hp_mem.2.1
      have hp_rgh : z < (n - p).minFac := hp_mem.2.2
      have hnp_shift : ¬ (n - p).Prime := by
        intro hq_pr
        exact hno ⟨p, n - p, Nat.prime_iff.mp hp_pr, Nat.prime_iff.mp hq_pr, by omega⟩
      have hm2 : 2 ≤ n - p := by omega
      have hmcube : n - p < (z + 1) ^ 3 := lt_of_lt_of_le (by omega) (le_of_lt hcube)
      obtain ⟨hu_pr, hv_pr, hzu, huv_le, huv_eq⟩ :=
        cube_rough_nonprime_is_typeII_semiprime hm2 hmcube hp_rgh hnp_shift
      have huv_bound : (n - p).minFac * ((n - p) / (n - p).minFac) ≤ n - 2 := by omega
      have hsub_eq : n - (n - p).minFac * ((n - p) / (n - p).minFac) = p := by omega
      have h_in := hcov (n - p).minFac ((n - p) / (n - p).minFac)
        hu_pr hv_pr hzu huv_le huv_bound (by rwa [hsub_eq])
      refine ⟨Finset.mem_product.mpr ⟨h_in.2, h_in.1⟩, ?_⟩
      dsimp [φ, ind]
      rw [if_pos ⟨huv_le, huv_bound, by rwa [hsub_eq]⟩]
    have hφ_inj : Set.InjOn φ ↑S := by
      intro p₁ hp₁ p₂ hp₂ hfeq
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1
      have hmul1 : (n - p₁).minFac * ((n - p₁) / (n - p₁).minFac) = n - p₁ :=
        Nat.mul_div_cancel' (Nat.minFac_dvd (n - p₁))
      have hmul2 : (n - p₂).minFac * ((n - p₂) / (n - p₂).minFac) = n - p₂ :=
        Nat.mul_div_cancel' (Nat.minFac_dvd (n - p₂))
      have heq_fst : (φ p₁).1 = (φ p₂).1 := congrArg Prod.fst hfeq
      have heq_snd : (φ p₁).2 = (φ p₂).2 := congrArg Prod.snd hfeq
      dsimp [φ] at heq_fst heq_snd
      have hprod_eq : n - p₁ = n - p₂ := by
        rw [← hmul1, ← hmul2, heq_fst, heq_snd]
      omega
    -- Lower-bound the sum of `ind` over `V_prime ×ˢ U` by `S.card`
    have himg_sub : S.image φ ⊆ V_prime ×ˢ U := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (hφ_maps p hp).1
    have h_ind_nn : ∀ x ∈ V_prime ×ˢ U, (0 : ℝ) ≤ ind x.2 x.1 := by
      intro x _
      dsimp [ind]
      split_ifs <;> norm_num
    have h_card_le_sum : (S.card : ℝ) ≤ ∑ v ∈ V_prime, ∑ u ∈ U, ind u v := by
      have hcard_img : (S.image φ).card = S.card := Finset.card_image_of_injOn hφ_inj
      have hsum_img : ∑ x ∈ S.image φ, ind x.2 x.1 = (S.card : ℝ) := by
        have h1_on : ∀ x ∈ S.image φ, ind x.2 x.1 = (1 : ℝ) := by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact (hφ_maps p hp).2
        rw [Finset.sum_congr rfl h1_on, Finset.sum_const, hcard_img, nsmul_eq_mul, mul_one]
      have hsum_prod : ∑ x ∈ S.image φ, ind x.2 x.1 ≤ ∑ x ∈ V_prime ×ˢ U, ind x.2 x.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun x hx _ => h_ind_nn x hx)
      rw [hsum_img, Finset.sum_product] at hsum_prod
      exact hsum_prod
    have h_split :
        ∑ v ∈ V_prime, ∑ u ∈ U, ind u v =
          (∑ v ∈ V_prime, ∑ u ∈ U, H_sh u v) + (∑ v ∈ V_prime, ∑ u ∈ U, R u v) := by
      have h_in : ∀ v ∈ V_prime,
          ∑ u ∈ U, ind u v = (∑ u ∈ U, H_sh u v) + (∑ u ∈ U, R u v) := by
        intro v _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp [R]
        ring
      rw [Finset.sum_congr rfl h_in, Finset.sum_add_distrib]
    have h_diff_le :
        (S.card : ℝ) - (∑ v ∈ V_prime, ∑ u ∈ U, H_sh u v) ≤ ∑ v ∈ V_prime, ∑ u ∈ U, R u v := by
      linarith
    have h_diff_pos : 0 < (S.card : ℝ) - (∑ v ∈ V_prime, ∑ u ∈ U, H_sh u v) := by linarith
    have h_sq_lower :
        ((S.card : ℝ) - (∑ v ∈ V_prime, ∑ u ∈ U, H_sh u v)) ^ 2 ≤
          (∑ v ∈ V_prime, ∑ u ∈ U, R u v) ^ 2 := by
      nlinarith
    have h_cs := h1 U V_prime V_rough R hsub hoff
    linarith

end OMA.R_GoldbachConjecture_goldbach_R6
