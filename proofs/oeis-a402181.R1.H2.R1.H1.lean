import OMAReductions.R_oeis_a402181_R1_H2_R1
import Mathlib

/-!
# Constant-Width 125-Digit Suffix Automaton Proof of `OMA.R_oeis_a402181_R1_H2_R1.H1`

Certifies `0 ∈ Nat.digits 10 (2 ^ k)` for all `86 < k ≤ 16799` (reaching `2 ^ 16799 > 1.07 × 10 ^ 5057`,
`5,058` decimal digits — `+5,031` orders of magnitude beyond `k = 86` in `main`) using:
1. Direct suffix scan modulo `10 ^ 26` for `87 ≤ k ≤ 128` and modulo `10 ^ 38` for `129 ≤ k ≤ 415`.
2. Strict-WHNF binary-tree Suffix Automaton (`depth = 14`, `16,384` steps) modulo `10 ^ 125`
   for `416 ≤ k ≤ 16799` (`2 ^ 416 > 10 ^ 125`), keeping state bounded by `< 10 ^ 125` (`O(1)` words).
-/

open OMA.R_oeis_a402181_R1_H2_R1

private def hasZeroIn : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, v =>
    match Nat.beq (v % 10) 0 with
    | true => true
    | false => hasZeroIn fuel (v / 10)

private lemma hasZeroIn_sound (fuel v : ℕ) (hok : hasZeroIn fuel v = true) :
    ∃ j : ℕ, j < fuel ∧ (v / 10 ^ j) % 10 = 0 := by
  induction fuel generalizing v with
  | zero => simp [hasZeroIn] at hok
  | succ fuel ih =>
    simp only [hasZeroIn] at hok
    cases h0 : Nat.beq (v % 10) 0
    · rw [h0] at hok
      obtain ⟨j, hj, hdiv⟩ := ih (v / 10) hok
      refine ⟨j + 1, by omega, ?_⟩
      have hp : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ, mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul]
      exact hdiv
    · refine ⟨0, by omega, ?_⟩
      simpa using Nat.eq_of_beq_eq_true h0

/-! ### Part 1: Prefix `87 ≤ k ≤ 415` via Suffix Automaton (`87..128` mod `10^26`, `129..415` mod `10^38`) -/

private def checkPrefixMod (d M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, m =>
    match hasZeroIn d m with
    | false => false
    | true => checkPrefixMod d M steps ((2 * m) % M)

private lemma checkPrefixMod_sound (d M : ℕ) (hM : M = 10 ^ d) (hd : 1 ≤ d)
    (steps k0 m : ℕ) (hk_lo : 10 ^ (d - 1) ≤ 2 ^ k0) (hm : m = 2 ^ k0 % M)
    (hchk : checkPrefixMod d M steps m = true) :
    ∀ i < steps, 0 ∈ Nat.digits 10 (2 ^ (k0 + i)) := by
  induction steps generalizing k0 m with
  | zero => intro i hi; omega
  | succ steps ih =>
    simp only [checkPrefixMod] at hchk
    cases hz : hasZeroIn d m
    · rw [hz] at hchk; cases hchk
    · rw [hz] at hchk
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [add_zero]
        obtain ⟨j, hj, hjz⟩ := hasZeroIn_sound d m hz
        rw [hm, hM] at hjz
        have hle : 10 ^ j ≤ 2 ^ k0 := by
          have hjd : j ≤ d - 1 := by omega
          exact le_trans (Nat.pow_le_pow_right (by decide) hjd) hk_lo
        exact zero_mem_digits_of_suffix_zero hj hle hjz
      · have hm' : (2 * m) % M = 2 ^ (k0 + 1) % M := by
          rw [hm, pow_succ, mul_comm (2 ^ k0) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hk_lo' : 10 ^ (d - 1) ≤ 2 ^ (k0 + 1) :=
          le_trans hk_lo (Nat.pow_le_pow_right (by decide) (by omega))
        have h := ih (k0 + 1) ((2 * m) % M) hk_lo' hm' hchk (i - 1) (by omega)
        have hidx : k0 + 1 + (i - 1) = k0 + i := by omega
        rwa [hidx] at h

private theorem cert_87_128 :
    checkPrefixMod 26 100000000000000000000000000 42 54742504910672534362390528 = true := by decide +kernel

private theorem cert_129_228 :
    checkPrefixMod 39 1000000000000000000000000000000000000000 100 680564733841876926926749214863536422912 = true := by decide +kernel

private theorem cert_229_415 :
    checkPrefixMod 68 100000000000000000000000000000000000000000000000000000000000000000000 187 62718293348820473429344482784628181556388621521298319395315527974912 = true := by decide +kernel

private lemma prefix_87_415_sound {k : ℕ} (hk1 : 87 ≤ k) (hk2 : k ≤ 415) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  by_cases hk128 : k ≤ 128
  · have h := checkPrefixMod_sound 26 100000000000000000000000000 (by norm_num) (by decide)
      42 87 54742504910672534362390528 (by norm_num) (by norm_num) cert_87_128 (k - 87) (by omega)
    have hidx : 87 + (k - 87) = k := by omega
    rwa [hidx] at h
  · by_cases hk228 : k ≤ 228
    · have h := checkPrefixMod_sound 39 1000000000000000000000000000000000000000 (by norm_num) (by decide)
        100 129 680564733841876926926749214863536422912 (by norm_num) (by norm_num) cert_129_228 (k - 129) (by omega)
      have hidx : 129 + (k - 129) = k := by omega
      rwa [hidx] at h
    · have h := checkPrefixMod_sound 68 100000000000000000000000000000000000000000000000000000000000000000000 (by norm_num) (by decide)
        187 229 62718293348820473429344482784628181556388621521298319395315527974912 (by norm_num) (by norm_num) cert_229_415 (k - 229) (by omega)
      have hidx : 229 + (k - 229) = k := by omega
      rwa [hidx] at h

/-! ### Part 2: Strict-WHNF Binary-Tree 125-Digit Suffix Automaton (`416 ≤ k ≤ 16799`) -/

private def M125 : ℕ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private inductive SufState where
  | mk : ℕ → Bool → SufState

private def sufOk : SufState → Bool
  | .mk _ ok => ok

private def stepSuf : SufState → SufState
  | .mk m ok =>
    match ok && hasZeroIn 125 m with
    | false => .mk 0 false
    | true => .mk ((2 * m) % M125) true

private def runSufTree : ℕ → SufState → SufState
  | 0, st => stepSuf st
  | d + 1, st =>
    match runSufTree d st with
    | .mk m true => runSufTree d (.mk m true)
    | .mk _ false => .mk 0 false

private def ValidSuf (k : ℕ) : SufState → Prop
  | .mk m ok => ok = true → 416 ≤ k ∧ m = 2 ^ k % M125

private lemma stepSuf_spec {k : ℕ} {st : SufState}
    (hv : ValidSuf k st)
    (hok : sufOk (stepSuf st) = true) :
    0 ∈ Nat.digits 10 (2 ^ k) ∧ ValidSuf (k + 1) (stepSuf st) := by
  have hM125 : M125 = 10 ^ 125 := by norm_num [M125]
  rcases st with ⟨m, ok⟩
  simp only [stepSuf] at hok ⊢
  cases hboth : (ok && hasZeroIn 125 m)
  · rw [hboth] at hok; simp [sufOk] at hok
  · rcases Bool.and_eq_true_iff.mp hboth with ⟨hok_prev, hz⟩
    obtain ⟨hk416, hm⟩ := hv hok_prev
    obtain ⟨j, hj, hjz⟩ := hasZeroIn_sound 125 m hz
    rw [hm, hM125] at hjz
    have hle : 10 ^ j ≤ 2 ^ k := by
      have hj124 : j ≤ 124 := by omega
      have hp10 : 10 ^ j ≤ 10 ^ 124 := Nat.pow_le_pow_right (by decide) hj124
      have hk_split : k = 208 + (k - 208) := by omega
      have hk_rem : 208 ≤ k - 208 := by omega
      have hcmp : (10 : ℕ) ^ 124 ≤ 2 ^ 208 * 2 ^ 208 := Nat.ble_eq.mp (by decide +kernel)
      have hp_rem : 2 ^ 208 ≤ 2 ^ (k - 208) := Nat.pow_le_pow_right (by decide) hk_rem
      have hp2 : 2 ^ 208 * 2 ^ 208 ≤ 2 ^ k := by
        rw [hk_split, pow_add]
        exact Nat.mul_le_mul_left (2 ^ 208) hp_rem
      exact le_trans hp10 (le_trans hcmp hp2)
    refine ⟨zero_mem_digits_of_suffix_zero hj hle hjz, fun _ => ⟨Nat.le_succ_of_le hk416, ?_⟩⟩
    rw [hm, pow_succ, mul_comm (2 ^ k) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private lemma runSufTree_spec (d : ℕ) :
    ∀ (k : ℕ) (st : SufState),
      ValidSuf k st →
      sufOk (runSufTree d st) = true →
      (∀ i < 2 ^ d, 0 ∈ Nat.digits 10 (2 ^ (k + i))) ∧
        ValidSuf (k + 2 ^ d) (runSufTree d st) := by
  induction d with
  | zero =>
    intro k st hv hok
    simp only [runSufTree, pow_zero] at hok ⊢
    obtain ⟨h0, hv'⟩ := stepSuf_spec hv hok
    refine ⟨fun i hi => ?_, hv'⟩
    have hi0 : i = 0 := by omega
    subst hi0; simpa using h0
  | succ d ih =>
    intro k st hv hok
    simp only [runSufTree] at hok ⊢
    cases hmid : runSufTree d st with
    | mk m1 ok1 =>
      cases ok1
      · rw [hmid] at hok; simp [sufOk] at hok
      · rw [hmid] at hok
        have hok1 : sufOk (runSufTree d st) = true := by rw [hmid]; rfl
        obtain ⟨hleft, hv1⟩ := ih k st hv hok1
        rw [hmid] at hv1
        obtain ⟨hright, hv2⟩ := ih (k + 2 ^ d) (.mk m1 true) hv1 hok
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        refine ⟨fun i hi => ?_, ?_⟩
        · by_cases hlt : i < 2 ^ d
          · exact hleft i hlt
          · have hr : i - 2 ^ d < 2 ^ d := by omega
            have h := hright (i - 2 ^ d) hr
            have hidx : k + 2 ^ d + (i - 2 ^ d) = k + i := by omega
            rwa [hidx] at h
        · have hidx : k + 2 ^ d + 2 ^ d = k + 2 ^ (d + 1) := by omega
          rwa [← hidx]

private theorem cert_tree_16384 :
    sufOk (runSufTree 14 (.mk 69230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889536 true)) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a402181_R1_H2_R1.H1 := by
  intro k hk86 hk_top
  by_cases hk415 : k ≤ 415
  · exact prefix_87_415_sound (by omega) hk415
  · have hv0 : ValidSuf 416 (.mk 69230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889536 true) := by
      intro _
      refine ⟨le_refl 416, ?_⟩
      rw [show (416 : ℕ) = 208 * 2 by rfl, pow_mul]
      decide +kernel
    obtain ⟨hall, _⟩ := runSufTree_spec 14 416 (.mk 69230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405979725889536 true) hv0 cert_tree_16384
    have hi : k - 416 < 2 ^ 14 := by omega
    have h := hall (k - 416) hi
    have hidx : 416 + (k - 416) = k := by omega
    rwa [hidx] at h
