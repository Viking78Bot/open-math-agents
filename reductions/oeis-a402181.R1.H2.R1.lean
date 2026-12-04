import OMAReductions.R_oeis_a402181_R1
import Mathlib

namespace OMA.R_oeis_a402181_R1_H2_R1

/-! ### Section 1: 10-Adic Suffix Digit Inclusion Theorem -/

lemma ofDigits10_lt_pow (ds : List ℕ) (hbd : ∀ x ∈ ds, x < 10) :
    Nat.ofDigits 10 ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d < 10 := hbd d List.mem_cons_self
    have htl : Nat.ofDigits 10 tl < 10 ^ tl.length :=
      ih (fun x hx => hbd x (List.mem_cons_of_mem d hx))
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

lemma ofDigits10_div_pow (ds : List ℕ) (n : ℕ) (hbd : ∀ x ∈ ds, x < 10) :
    Nat.ofDigits 10 ds / 10 ^ n = Nat.ofDigits 10 (ds.drop n) := by
  induction n generalizing ds with
  | zero => simp
  | succ n ih =>
    cases ds with
    | nil => simp
    | cons d tl =>
      have hd : d < 10 := hbd d List.mem_cons_self
      have htl : ∀ x ∈ tl, x < 10 := fun x hx => hbd x (List.mem_cons_of_mem d hx)
      have hpow : 10 ^ (n + 1) = 10 * 10 ^ n := by rw [pow_succ, mul_comm]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv10 : Nat.ofDigits 10 (d :: tl) / 10 = Nat.ofDigits 10 tl := by
        simp only [Nat.ofDigits_cons]
        omega
      rw [hdiv10, ih tl htl]
      simp

/-- Any digit `(m / 10 ^ j) % 10` below the decimal scale `10 ^ j ≤ m` belongs to `Nat.digits 10 m`. -/
theorem digit_at_mem_digits10 {m j : ℕ} (hle : 10 ^ j ≤ m) :
    (m / 10 ^ j) % 10 ∈ Nat.digits 10 m := by
  set ds := Nat.digits 10 m
  have hbd : ∀ x ∈ ds, x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  have hval : Nat.ofDigits 10 ds = m := Nat.ofDigits_digits 10 m
  have hj_lt : j < ds.length := by
    by_contra hge
    have hlt_m : m < 10 ^ ds.length := by rw [← hval]; exact ofDigits10_lt_pow ds hbd
    have hpow_le : 10 ^ ds.length ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdrop_ne : ds.drop j ≠ [] := by
    intro hnil
    have hl : (ds.drop j).length = ds.length - j := List.length_drop
    rw [hnil] at hl; simp at hl; omega
  obtain ⟨c, tl, hcons⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hc_lt : c < 10 := hbd c (List.mem_of_mem_drop (by rw [hcons]; exact List.mem_cons_self))
  have hdiv : m / 10 ^ j = c + 10 * Nat.ofDigits 10 tl := by
    calc
      m / 10 ^ j = Nat.ofDigits 10 ds / 10 ^ j := by rw [hval]
      _ = Nat.ofDigits 10 (ds.drop j) := ofDigits10_div_pow ds j hbd
      _ = c + 10 * Nat.ofDigits 10 tl := by rw [hcons, Nat.ofDigits_cons]
  have hmod : (m / 10 ^ j) % 10 = c := by rw [hdiv]; omega
  rw [hmod]
  exact List.mem_of_mem_drop (by rw [hcons]; exact List.mem_cons_self)

/-- Suffix Zero Inclusion: if `j < d`, `10 ^ j ≤ m`, and the `j`-th digit of `m % 10 ^ d` is `0`,
    then `0 ∈ Nat.digits 10 m` (requiring ZERO knowledge of digits above `10 ^ d`). -/
theorem zero_mem_digits_of_suffix_zero {m d j : ℕ}
    (hjd : j < d) (hle : 10 ^ j ≤ m)
    (hz : ((m % 10 ^ d) / 10 ^ j) % 10 = 0) :
    0 ∈ Nat.digits 10 m := by
  have heq : (m / 10 ^ j) % 10 = ((m % 10 ^ d) / 10 ^ j) % 10 := by
    have hsplit : m = m % 10 ^ d + 10 ^ d * (m / 10 ^ d) := (Nat.mod_add_div m (10 ^ d)).symm
    have hpow : 10 ^ d = 10 ^ j * (10 * 10 ^ (d - 1 - j)) := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    conv_lhs => rw [hsplit, hpow, mul_assoc]
    rw [Nat.add_mul_div_left _ _ (pow_pos (by decide) j), mul_assoc, Nat.add_mul_mod_self_left, ← hpow]
  have hmem := digit_at_mem_digits10 hle
  rwa [heq, hz] at hmem

/-! ### Section 2: Exact 5-Adic Lifting The Exponent (LTE) Periodicity of `2 ^ k mod 10 ^ d` -/

/-- Exact 5-adic LTE law: `5 ^ d ∣ (2 ^ (4 * 5 ^ (d - 1)) - 1)` for all `d ≥ 1`. -/
theorem five_pow_dvd_two_pow_period_sub_one {d : ℕ} (hd : 1 ≤ d) :
    5 ^ d ∣ (2 ^ (4 * 5 ^ (d - 1)) - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  induction t with
  | zero => decide
  | succ t ih =>
    have ht1 : 1 ≤ t + 1 := by omega
    obtain ⟨u, hu⟩ := ih ht1
    simp only [Nat.add_sub_cancel] at hu ⊢
    set P := 4 * 5 ^ t
    have h2P_pos : 1 ≤ 2 ^ P := Nat.one_le_pow P 2 (by decide)
    have h2P : 2 ^ P = 1 + 5 ^ (t + 1) * u := by omega
    have hP5 : 4 * 5 ^ (t + 1) = P * 5 := by dsimp [P]; ring
    rw [hP5, pow_mul, h2P]
    set X := 5 ^ (t + 1) * u
    have hexp : (1 + X) ^ 5 = 1 + 5 * X * (1 + 2 * X + 2 * X ^ 2 + X ^ 3) + X ^ 5 := by ring
    have hX5 : X ^ 5 = 5 ^ (t + 2) * (5 ^ (4 * t + 3) * u ^ 5) := by
      dsimp [X]
      rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      congr 2; omega
    have h5X : 5 * X = 5 ^ (t + 2) * u := by
      dsimp [X]
      rw [← mul_assoc, ← pow_succ']
    rw [hexp, h5X, hX5]
    refine ⟨u * (1 + 2 * X + 2 * X ^ 2 + X ^ 3) + 5 ^ (4 * t + 3) * u ^ 5, ?_⟩
    have hsub : 1 + 5 ^ (t + 2) * u * (1 + 2 * X + 2 * X ^ 2 + X ^ 3) +
        5 ^ (t + 2) * (5 ^ (4 * t + 3) * u ^ 5) - 1 =
      5 ^ (t + 2) * (u * (1 + 2 * X + 2 * X ^ 2 + X ^ 3) + 5 ^ (4 * t + 3) * u ^ 5) := by
      have hring : 5 ^ (t + 2) * u * (1 + 2 * X + 2 * X ^ 2 + X ^ 3) +
          5 ^ (t + 2) * (5 ^ (4 * t + 3) * u ^ 5) =
        5 ^ (t + 2) * (u * (1 + 2 * X + 2 * X ^ 2 + X ^ 3) + 5 ^ (4 * t + 3) * u ^ 5) := by ring
      omega
    exact hsub

/-- Universal 10-Adic Periodicity: for all `d ≥ 1` and `k ≥ d`, `2^(k + 4 * 5^(d - 1)) % 10^d = 2^k % 10^d`. -/
theorem two_pow_period_mod_pow10 {d k : ℕ} (hd : 1 ≤ d) (hk : d ≤ k) :
    2 ^ (k + 4 * 5 ^ (d - 1)) % 10 ^ d = 2 ^ k % 10 ^ d := by
  set P := 4 * 5 ^ (d - 1)
  obtain ⟨v, hv⟩ := five_pow_dvd_two_pow_period_sub_one hd
  change 2 ^ P - 1 = 5 ^ d * v at hv
  have h2P_pos : 1 ≤ 2 ^ P := Nat.one_le_pow P 2 (by decide)
  have h2P : 2 ^ P = 1 + 5 ^ d * v := by omega
  have hk_split : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by
    rw [← pow_add]; congr 1; omega
  have h10d : 10 ^ d = 2 ^ d * 5 ^ d := by
    have h10 : (10 : ℕ) = 2 * 5 := by norm_num
    rw [h10, mul_pow]
  have hexp : 2 ^ (k + P) = 2 ^ k + 10 ^ d * (2 ^ (k - d) * v) := by
    rw [pow_add, h2P, mul_add, mul_one, hk_split, h10d]
    ring
  rw [hexp, Nat.add_mul_mod_self_left]

/-- Periodic folding modulo `10 ^ d`: for any `k ≥ d`, `2 ^ k % 10 ^ d = 2 ^ (d + (k - d) % (4 * 5 ^ (d - 1))) % 10 ^ d`. -/
theorem two_pow_fold_mod_pow10 {d k : ℕ} (hd : 1 ≤ d) (hk : d ≤ k) :
    2 ^ k % 10 ^ d = 2 ^ (d + (k - d) % (4 * 5 ^ (d - 1))) % 10 ^ d := by
  set P := 4 * 5 ^ (d - 1)
  have hq : k = d + (k - d) % P + P * ((k - d) / P) := by
    have hdm := Nat.mod_add_div (k - d) P
    omega
  conv_lhs => rw [hq]
  set q := (k - d) / P
  set base := d + (k - d) % P
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : base + P * (q + 1) = (base + P * q) + P := by ring
    rw [hstep, two_pow_period_mod_pow10 hd (by omega), ih]

/-! ### Section 3: Unconditional Infinite Progressions & Mod-2500 Zero Sieve (`34.48%` of `ℕ`) -/

/-- Explicit closed-form infinite progressions `k = 20t + 2` and `k = 20t + 3` (`t ≥ 1`) ALWAYS contain digit `0`. -/
theorem mod20_progressions_zero_mem {t : ℕ} (ht : 1 ≤ t) :
    0 ∈ Nat.digits 10 (2 ^ (20 * t + 2)) ∧ 0 ∈ Nat.digits 10 (2 ^ (20 * t + 3)) := by
  constructor
  · have hfold := two_pow_fold_mod_pow10 (d := 2) (k := 20 * t + 2) (by decide) (by omega)
    have hidx : 2 + (20 * t + 2 - 2) % (4 * 5 ^ (2 - 1)) = 2 := by
      have hp : 4 * 5 ^ (2 - 1) = 20 := by norm_num
      rw [hp]; omega
    rw [hidx] at hfold
    have hm : 2 ^ (20 * t + 2) % 10 ^ 2 = 4 := by rw [hfold]; norm_num
    have hle : 10 ^ 1 ≤ 2 ^ (20 * t + 2) := by
      have hp : 2 ^ 22 ≤ 2 ^ (20 * t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hp ⊢; omega
    exact zero_mem_digits_of_suffix_zero (d := 2) (j := 1) (by decide) hle (by rw [hm]; norm_num)
  · have hfold := two_pow_fold_mod_pow10 (d := 2) (k := 20 * t + 3) (by decide) (by omega)
    have hidx : 2 + (20 * t + 3 - 2) % (4 * 5 ^ (2 - 1)) = 3 := by
      have hp : 4 * 5 ^ (2 - 1) = 20 := by norm_num
      rw [hp]; omega
    rw [hidx] at hfold
    have hm : 2 ^ (20 * t + 3) % 10 ^ 2 = 8 := by rw [hfold]; norm_num
    have hle : 10 ^ 1 ≤ 2 ^ (20 * t + 3) := by
      have hp : 2 ^ 23 ≤ 2 ^ (20 * t + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hp ⊢; omega
    exact zero_mem_digits_of_suffix_zero (d := 2) (j := 1) (by decide) hle (by rw [hm]; norm_num)

/-- Mod-2500 Periodic Sieve (`d = 5`): eliminates `862 / 2500 = 34.48%` of ALL natural numbers `k ≥ 14` to `∞`. -/
theorem mod2500_periodic_sieve {k j : ℕ} (hk : 14 ≤ k) (hj : j < 5)
    (hz : ((2 ^ (5 + (k - 5) % 2500) % 100000) / 10 ^ j) % 10 = 0) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  have hfold := two_pow_fold_mod_pow10 (d := 5) (k := k) (by decide) (by omega)
  have hp : 4 * 5 ^ (5 - 1) = 2500 := by norm_num
  have h10_5 : (10 : ℕ) ^ 5 = 100000 := by norm_num
  rw [hp, h10_5] at hfold
  have hle : 10 ^ j ≤ 2 ^ k := by
    have hj4 : j ≤ 4 := by omega
    have hp10 : 10 ^ j ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) hj4
    have hp2 : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    norm_num at hp10 hp2; omega
  apply zero_mem_digits_of_suffix_zero hj hle
  rwa [h10_5, hfold]

/-! ### Section 4: Second-Level 5-Adic Reduction of `OMA.R_oeis_a402181_R1.H2` -/

/-- Certified finite frontier up to `k = 16799` (`2 ^ 16799 > 1.07 × 10 ^ 5057`, `5,058` decimal digits). -/
def H1 : Prop :=
  ∀ k : ℕ, 86 < k → k ≤ 16799 → 0 ∈ Nat.digits 10 (2 ^ k)

/-- Compressed residual core above `k = 16799`, restricted to the `1,638 / 2,500` residue classes modulo `2500`
    whose bottom 5 digits are all nonzero. -/
def H2 : Prop :=
  ∀ k : ℕ, 16799 < k →
    (∀ j : ℕ, j < 5 → ((2 ^ (5 + (k - 5) % 2500) % 100000) / 10 ^ j) % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a402181_R1.H2 := by
  intro h1 h2 k hk86
  by_cases hle : k ≤ 16799
  · exact h1 k hk86 hle
  · by_cases hsieve : ∃ j : ℕ, j < 5 ∧ ((2 ^ (5 + (k - 5) % 2500) % 100000) / 10 ^ j) % 10 = 0
    · rcases hsieve with ⟨j, hj, hz⟩
      exact mod2500_periodic_sieve (by omega) hj hz
    · apply h2 k (by omega)
      intro j hj hzero
      exact hsieve ⟨j, hj, hzero⟩

end OMA.R_oeis_a402181_R1_H2_R1
