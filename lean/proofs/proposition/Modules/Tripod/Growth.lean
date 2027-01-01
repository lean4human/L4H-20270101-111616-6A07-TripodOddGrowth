import Target
import Tripod.Bridge

open PowerSeries

noncomputable def Tripod.growthFactors (i : ℕ) : PowerSeries ℤ :=
  rescale (-1 : ℤ) (tripodGeometric (-1) i)

theorem Tripod.growthFactorCancel (i : ℕ) :
    (1 + (-X)^(i+1)) * growthFactors (i+1) = 1 := by
  have h : (1 + X^(i+1)) * tripodGeometric (-1) (i+1) = 1 := by
    apply geometricCancel _ (by omega)
    intro j
    rw [tripodGeometric, coeff_mk]
  simpa only [growthFactors, map_mul, map_add, map_one, map_pow, rescale_neg_one_X] using
    congrArg (rescale (-1 : ℤ)) h

noncomputable def Tripod.growthTrunc (g : ℕ → PowerSeries ℤ) (cutoff : ℕ) : PowerSeries ℤ :=
  (1-X^2) * (segment g 0 cutoff * halfSum g cutoff)

theorem Tripod.coeffAtCutoff (n t : ℕ) :
    (-1 : ℤ)^n * tripodCoeff 1 1 1 (-1) (-1) (-1) n =
      coeff n (segment growthFactors 0 (n+1+t) * halfSum growthFactors (n+1+t)) := by
  unfold tripodCoeff
  rw [← coeff_rescale]
  have step : rescale (-1 : ℤ) (tripodTrunc 1 1 1 (-1) (-1) (-1) n) =
      truncated (-X) growthFactors (n+1) := by
    simp only [tripodTrunc, truncated, segment, Nat.one_mul, Nat.zero_add, map_sum, map_mul,
      map_pow, map_prod, rescale_neg_one_X, growthFactors]
  rw [step, degreeReduce _ growthFactorCancel, extendCutoff _ growthFactorCancel]

theorem Tripod.diffAtDegree (n : ℕ) :
    coeff (n+2) (growthTrunc growthFactors (n+3)) =
      (-1 : ℤ)^(n+2) *
        (tripodCoeff 1 1 1 (-1) (-1) (-1) (n+2) - tripodCoeff 1 1 1 (-1) (-1) (-1) n) := by
  have h := coeffAtCutoff (n+2) 0
  have h' := coeffAtCutoff n 2
  rw [show n+2+1+0=n+3 by omega] at h
  rw [show n+1+2=n+3 by omega] at h'
  rw [growthTrunc, sub_mul, one_mul, map_sub, coeff_X_pow_mul, ← h, ← h', pow_add, mul_sub]
  norm_num
