import OMAReductions.R_oeis_a401001_R1
import Mathlib

/-!
# Proof of `oeis-a401001.R1.H1` 
-/

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_oeis_a401001_R1.H1 := by
  try unfold OMA.R_oeis_a401001_R1.H1 at *
  intros
  try simp only [OMA.R_oeis_a401001_R1.H1] at *
  first
  | (apply Finset.sum_mul_sq_le_sq_mul_sq)
  | positivity
  | gcongr
  | nlinarith
