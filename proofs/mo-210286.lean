import OMAStatements.S_mo_210286
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_210286.main := by
  try unfold OMA.S_mo_210286.f OMA.S_mo_210286.HasRank
  decide +kernel
