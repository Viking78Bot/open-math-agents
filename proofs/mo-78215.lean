import OMAStatements.S_mo_78215
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_78215.main := by
  try unfold OMA.S_mo_78215.stepMinus OMA.S_mo_78215.stepPlus
  decide +kernel
