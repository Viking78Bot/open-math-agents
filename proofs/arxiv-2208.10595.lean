import OMAStatements.S_arxiv_2208_10595
import Mathlib

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595.main := by
  intros
  nlinarith
