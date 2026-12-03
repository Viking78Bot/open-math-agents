import OMAReductions.R_oeis_a077402_R1
import Mathlib

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  first
  | (unfold OMA.R_oeis_a077402_R1.H1 OMA.S_oeis_a077402.revAdd3 OMA.S_oeis_a077402.isPalBase3; decide +kernel)
  | (try simp only [OMA.R_oeis_a077402_R1.H1, OMA.S_oeis_a077402.revAdd3, OMA.S_oeis_a077402.isPalBase3] at *; intros; try simp only [OMA.R_oeis_a077402_R1.H1, OMA.S_oeis_a077402.revAdd3, OMA.S_oeis_a077402.isPalBase3] at *; first | omega | norm_num | ring_nf | linarith | nlinarith | (push_cast; field_simp; ring) | (use 0; norm_num; omega) | (use 1; norm_num; omega) | (use 2; norm_num; omega) | decide +kernel | aesop)
