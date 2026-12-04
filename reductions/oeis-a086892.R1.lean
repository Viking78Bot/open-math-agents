import OMAStatements.S_oeis_a086892
import Mathlib

namespace OMA.R_oeis_a086892_R1

def H1 : Prop :=
  ∃ n : ℕ, 25 ≤ n ∧ (1 ≤ n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1)

def H2 : Prop :=
  ∀ M : ℕ, 25 ≤ M → ∃ n : ℕ, M < n ∧ (1 ≤ n ∧ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) = 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086892.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 25
  · obtain ⟨n, hge, hp⟩ := h1
    exact ⟨n, hp, by omega⟩
  · obtain ⟨n, hgt, hp⟩ := h2 a (by omega)
    exact ⟨n, hp, hgt⟩

end OMA.R_oeis_a086892_R1
