import OMAReductions.R_mo_485166_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_485166_R1.H1 := by
  constructor
  · intro a b hab
    dsimp only at hab
    have h3 : a ^ 3 = b ^ 3 := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    · have : b ^ 3 < a ^ 3 := Nat.pow_lt_pow_left hgt (by norm_num)
      omega
  · intro m
    exact ⟨⟨4 * m ^ 3, by ring⟩, ⟨2 * m, by ring⟩⟩
