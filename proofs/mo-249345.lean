import OMAStatements.S_mo_249345
import Mathlib

/-!
# Formal Proof / Reduction `mo-249345`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_249345.main := by
  try unfold OMA.S_mo_249345.xs at *
  try unfold OMA.S_mo_249345.load at *
  try unfold OMA.S_mo_249345.makespan at *
  try unfold OMA.S_mo_249345.sumsq at *
  try simp only [OMA.S_mo_249345.xs, OMA.S_mo_249345.load, OMA.S_mo_249345.makespan, OMA.S_mo_249345.sumsq] at *
  first | rfl | decide +kernel | norm_num
