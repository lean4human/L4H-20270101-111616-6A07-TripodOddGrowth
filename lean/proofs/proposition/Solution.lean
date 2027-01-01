import Target
import Tripod.GrowthStrict

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have h := Tripod.signedGrowth (2*n+1) (by omega)
  rw [show 2*n+1+2 = 2*n+3 by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul] at h
  norm_num at h
  omega
