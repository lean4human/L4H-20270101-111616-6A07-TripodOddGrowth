import Tripod.OddExpansion

namespace Tripod
open PowerSeries
noncomputable section

def growthFloor : PowerSeries ℤ := 1-X+X^5*positiveDen 1

theorem growthFloorStrict (n : ℕ) (hn : 5 ≤ n) : coeff n growthFloor = 1 := by
  have h : ∀ j : ℕ, coeff j (positiveDen 1) = 1 := by
    intro j
    induction j with
    | zero =>
      rw [denExpand 1 (by decide), map_add, coeff_one, coeff_X_pow_mul']
      simp
    | succ j ih =>
      rw [denExpand 1 (by decide), map_add, coeff_one, coeff_X_pow_mul]
      simp [ih]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [growthFloor, map_add, map_sub, coeff_one, coeff_X, add_comm 5 j, coeff_X_pow_mul, h]
  simp

theorem growth_front (j : PowerSeries ℤ)
    (hj : PositivePart (j - X^2 * positiveDen 2))
    (hb : PositivePart ((1-X)*growthV + X^2*growthV*j -
      X^4*positiveDen 2*(growthV-growthBase) - growthFloor)) (m : ℕ) :
    PositivePart ((growthV + growthZ m) * (1-X + X^2*j) - growthFloor) := by
  have h := positiveMul (positiveMul (positivePower 2) (growthZ_positive m)) hj
  convert positiveAdd (positiveAdd hb (growth_shift m)) (positiveAdd (growthZ_positive m) h) using 1
  ring

theorem growth_later (j : PowerSeries ℤ)
    (hv : PositivePart (growthV*j)) (hd : PositivePart (positiveDen 4*j)) (m : ℕ) :
    PositivePart ((growthV + growthZ m) * j) := by
  have h := positiveMul (growthZ_remove m) hd
  rw [add_mul]
  apply positiveAdd hv
  convert h using 1
  linear_combination -(growthZ m * j) * denCancel 4 (by decide)

def growthJ (i : ℕ) : PowerSeries ℤ :=
  block X (X^(2*i+2)) (segment growthFactors 0 (2*i+2)) (sideInv (2*i+1))
    ((2-segment growthFactors 0 (2*i+2)) * sideInv (2*i+2))

def growthSum (k : ℕ) : PowerSeries ℤ :=
  1-X + ∑ i ∈ Finset.range k, (X^(2*i+1))^2 * growthJ i

theorem growth_sum_positive
    (hj : PositivePart (growthJ 0 - X^2 * positiveDen 2))
    (hb : PositivePart ((1-X)*growthV + X^2*growthV*growthJ 0 -
      X^4*positiveDen 2*(growthV-growthBase) - growthFloor))
    (hv : ∀ i, PositivePart (growthV * growthJ (i+1)))
    (hd : ∀ i, PositivePart (positiveDen 4 * growthJ (i+1))) (m k : ℕ) :
    PositivePart ((growthV + growthZ m) * growthSum (k+1) - growthFloor) := by
  induction k with
  | zero =>
    simpa [growthSum] using growth_front _ hj hb m
  | succ k ih =>
    rw [show growthSum (k+1+1) = growthSum (k+1) + (X^(2*(k+1)+1))^2 * growthJ (k+1)
      by unfold growthSum; rw [Finset.sum_range_succ, add_assoc]]
    rw [mul_add, mul_left_comm _ ((X^(2*(k+1)+1))^2), add_sub_right_comm, pow_two]
    exact positiveAdd ih (positiveMul (positiveMul (positivePower (2*(k+1)+1)) (positivePower (2*(k+1)+1)))
      (growth_later _ (hv k) (hd k) m))

theorem growth_extract (n k : ℕ) (hn : n ≤ 2*k) :
    coeff (n+2) (growthTrunc growthFactors (2*(k+1)+1)) =
      coeff (n+2) ((growthV + growthZ n) * growthSum (k+1)) := by
  have h := pairedSum X (segment growthFactors 0) sideInv (by simp [segment])
    (segmentStep _ growthFactorCancel) sideCancel (k+1)
  have e : (1+X)*halfSum growthFactors (2*(k+1)+1) =
      growthSum (k+1) + X^(2*(k+1)+1)*(2-segment growthFactors 0 (2*(k+1))) := by
    simpa only [halfSum, growthSum, growthJ, Nat.zero_add] using h
  rw [growthTrunc, mul_left_comm, growthOddBridge _ _ _ (by omega),
    mul_left_comm (1+X) (1-X^2), e, mul_right_comm, stairs_split, mul_add]
  apply vanishTail
  rw [add_sub_cancel_left, mul_left_comm]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _

theorem difference_floor
    (hj : PositivePart (growthJ 0 - X^2 * positiveDen 2))
    (hb : PositivePart ((1-X)*growthV + X^2*growthV*growthJ 0 -
      X^4*positiveDen 2*(growthV-growthBase) - growthFloor))
    (hv : ∀ i, PositivePart (growthV * growthJ (i+1)))
    (hd : ∀ i, PositivePart (positiveDen 4 * growthJ (i+1))) (n : ℕ) (hn : 3 ≤ n) :
    0 < (-1 : ℤ)^(n+2) *
        (tripodCoeff 1 1 1 (-1) (-1) (-1) (n+2) - tripodCoeff 1 1 1 (-1) (-1) (-1) n) := by
  have bound := growth_sum_positive hj hb hv hd n n (n+2)
  rw [map_sub, growthFloorStrict _ (by omega), ← growth_extract n n (by omega)] at bound
  have h := coeffAtCutoff (n+2) n
  have h' := coeffAtCutoff n (n+2)
  rw [show n+2+1+n=2*(n+1)+1 by omega] at h
  rw [show n+1+(n+2)=2*(n+1)+1 by omega] at h'
  rw [growthTrunc, sub_mul, one_mul, map_sub, coeff_X_pow_mul, ← h, ← h'] at bound
  rw [pow_add, mul_sub]
  rw [pow_add] at bound
  norm_num at bound ⊢
  omega

end
end Tripod
