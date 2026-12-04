import OMAStatements.S_mo_37582
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_37582.main := by
  try unfold OMA.S_mo_37582.v OMA.S_mo_37582.s OMA.S_mo_37582.Cmax
  decide +kernel
