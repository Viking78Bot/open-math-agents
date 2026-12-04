import OMAStatements.S_mo_486049
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_486049.main := by
  try unfold OMA.S_mo_486049.swapAt OMA.S_mo_486049.ascents OMA.S_mo_486049.ways
  decide +kernel
