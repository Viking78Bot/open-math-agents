import OMAStatements.S_oeis_a316984
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a316984.main := by
  try unfold OMA.S_oeis_a316984.a
  decide +kernel
