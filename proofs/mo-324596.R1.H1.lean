import OMAReductions.R_mo_324596_R1
import Mathlib

/-!
# formal V53 Verified Base-Stratum Certificate `mo-324596.R1.H1`
-/

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_mo_324596_R1.H1 := by
  try unfold OMA.R_mo_324596_R1.H1 at *
  intro p hlt
  interval_cases p <;> (
    try unfold OMA.R_mo_324596_R1.H1 at *
    first | decide +kernel | norm_num | omega | ring_nf | positivity)
