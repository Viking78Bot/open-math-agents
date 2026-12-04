import OMAStatements.S_mo_385374
import Mathlib

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : type_of% @OMA.S_mo_385374.main := by
  try unfold OMA.S_mo_385374.partsAux OMA.S_mo_385374.partitions OMA.S_mo_385374.removeCell OMA.S_mo_385374.sytAux OMA.S_mo_385374.syt OMA.S_mo_385374.comajS
  decide +kernel
