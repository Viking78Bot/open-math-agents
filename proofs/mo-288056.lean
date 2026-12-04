import OMAStatements.S_mo_288056
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_288056.main := by
  try unfold OMA.S_mo_288056.addable OMA.S_mo_288056.addBox OMA.S_mo_288056.step OMA.S_mo_288056.walkProb
  decide +kernel
