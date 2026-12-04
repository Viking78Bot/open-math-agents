import OMAStatements.S_oeis_a211865
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a211865.main := by
  try unfold OMA.S_oeis_a211865.a211865
  decide +kernel
