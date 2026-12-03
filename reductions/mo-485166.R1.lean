import OMAStatements.S_mo_485166
import Mathlib

namespace OMA.R_mo_485166_R1

def H1 : Prop :=
  Function.Injective (fun m : ℕ => 8 * m ^ 3) ∧
    ∀ m : ℕ, Even (8 * m ^ 3) ∧ ∃ k : ℕ, 8 * m ^ 3 = k ^ 3

def H2 : Prop :=
  Set.Infinite {m : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 8 * m ^ 3 = p + q}

lemma even_cube_goldbach_subset (h1 : H1) :
    (fun m : ℕ => 8 * m ^ 3) '' {m : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 8 * m ^ 3 = p + q} ⊆
      {n : ℕ | Even n ∧ (∃ k : ℕ, n = k ^ 3) ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q} := by
  rintro n ⟨m, hm, rfl⟩
  exact ⟨(h1.2 m).1, (h1.2 m).2, hm⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_485166.main := by
  intro h1 h2
  exact (h2.image h1.1.injOn).mono (even_cube_goldbach_subset h1)

end OMA.R_mo_485166_R1
