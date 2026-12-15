import OMAStatements.S_mo_324596
import Mathlib

/-!
# formal V53 Invented Prefix-Tail Stratum Reduction `mo-324596.R1`

Splits `mo-324596` at threshold `p = 12` into a finite verifiable base
stratum `H1` (`p < 12`) and the asymptotic high-layer tail `H2` (`12 ≤ p`).
-/

namespace OMA.R_mo_324596_R1

open scoped BigOperators
open OMA.S_mo_324596

def H1 : Prop :=
  ∀ (p : ℕ), p < 12 → (p.Prime → 10^9 ≤ p → ∀ χ : DirichletCharacter ℂ p, χ.conductor = p → ‖∑ r ∈ Nat.primesLE ⌊(p : ℝ) / 2⌋₊, χ (r : ZMod p)‖ ≤ 2 * Real.sqrt p * Real.log p)

def H2 : Prop :=
  ∀ (p : ℕ), 12 ≤ p → (p.Prime → 10^9 ≤ p → ∀ χ : DirichletCharacter ℂ p, χ.conductor = p → ‖∑ r ∈ Nat.primesLE ⌊(p : ℝ) / 2⌋₊, χ (r : ZMod p)‖ ≤ 2 * Real.sqrt p * Real.log p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_324596.main := by
  intro h1 h2 p
  rcases Nat.lt_or_ge p 12 with hlt | hge
  · exact h1 p hlt
  · exact h2 p hge

end OMA.R_mo_324596_R1
