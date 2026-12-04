import OMAStatements.S_mo_472517
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_472517.main := by
  try unfold OMA.S_mo_472517.roots OMA.S_mo_472517.count
  decide +kernel
