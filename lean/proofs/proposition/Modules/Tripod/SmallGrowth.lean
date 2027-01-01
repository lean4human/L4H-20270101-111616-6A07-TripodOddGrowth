import Tripod.Period

namespace Tripod
open PowerSeries
noncomputable section

def growthNum (a : ℕ) (c t : PowerSeries ℤ) : PowerSeries ℤ :=
  (1-X+X^a)*c*(1-X^a)*(1+X^(a+1)) +
  2*X*(1+X)*(c-t)*(1+X^(a+1)) -
  X^3*(1+X)*(2*t-c)*(1-X^a)

def growthQ (a : ℕ) (t : PowerSeries ℤ) : PowerSeries ℤ :=
  t*(1-X^a)*(1+X^(a+1))

theorem growth_clear (i : ℕ) (c t : PowerSeries ℤ)
    (hc : t * shaped i = c) :
    growthJ i * growthQ (2*i+2) t = growthNum (2*i+2) c t := by
  rw [growthJ, sideEven, show 2*i+2=2*(i+1) by omega, seriesShape _ growthFactorCancel,
    show 2*(i+1)=2*i+2 by omega, block, growthQ, growthNum, pow_succ X (2*i+2),
    mul_comm (X^(2*i+2)) X, ← hc]
  linear_combination
    (2*X*(1+X)*(shaped i-1)*t*(1+X*X^(2*i+2))) * denCancel (2*i+2) (by omega) -
    (X^3*(1+X)*(2-shaped i)*t*(1-X^(2*i+2))) * sideOdd i

def growthT1 : PowerSeries ℤ := 1-X^4
def growthN1 := growthNum 2 (1+X) growthT1
def growthD1 := growthQ 2 growthT1

theorem growth_clear_one : growthJ 0 * growthD1 = growthN1 := by
  apply growth_clear
  simp [shaped, stripped, oddRest, denRest, growthT1]
  rw [mul_left_comm, denCancel 4 (by decide), mul_one]

theorem growth_unit_one : IsUnit growthD1 := by
  rw [isUnit_iff_constantCoeff]
  simp [growthD1, growthQ, growthT1]

theorem growth_reserve :
    PositivePart (growthJ 0 - X^2 * positiveDen 2) := by
  have h : PositivePart ((1-X^2) * (growthJ 0 - X^2 * positiveDen 2) -
      2*X^3) := by
    apply lift_periodic _ [] [1,0,0,0,1,3,4,3,1,0,1,3,3,3,1] 12
      (by simp) (by decide) _ (by decide)
    simp only [List.map_nil, List.prod_nil, mul_one]
    have hz : (1-X^2) * (growthJ 0 - X^2 * positiveDen 2) =
        (1-X^2)*growthJ 0 - X^2 := by
      linear_combination -(X^2) * denCancel 2 (by decide)
    rw [hz]
    apply growth_unit_one.mul_left_cancel
    rw [mul_comm growthD1, mul_right_comm _ _ growthD1, sub_mul _ _ growthD1, sub_mul _ _ growthD1, mul_assoc _ (growthJ 0), growth_clear_one]
    simp only [growthD1, growthN1, growthT1, growthQ, growthNum, polySeries, map_zero, map_one,
      map_ofNat]
    ring
  have h' := positiveMul (denPositive 2 (by decide)) h
  have g := positiveAdd h' (positiveMul (denPositive 2 (by decide))
    (positiveMul (positiveAdd positiveOne positiveOne) (positivePower 3)))
  convert g using 1
  linear_combination -(growthJ 0 - X^2 * positiveDen 2) * denCancel 2 (by decide)

def vNum : PowerSeries ℤ := (1-X^4)*growthBase + (X^8+X^15)

theorem clearV : growthV * (1-X^4) = vNum := by
  unfold growthV vNum
  linear_combination (X^8+X^15) * denCancel 4 (by decide)

theorem clearPositive {f q : PowerSeries ℤ} (hq : IsUnit q)
    (steps : List ℕ) (p : List ℤ) (step : ℕ)
    (hp : ∀ j ∈ steps, 0 < j) (hs : 0 < step)
    (he : f * q * (steps.map (fun j => 1-X^j)).prod * (1-X^step) = polySeries p * q)
    (h : ∀ n : Fin (p.length + step), 0 ≤ periodicCoeff p step n) :
    PositivePart f := by
  apply lift_periodic f steps p step hp hs _ h
  apply hq.mul_right_cancel
  rw [mul_right_comm _ _ q, mul_right_comm f _ q, he]

def baseExpr : PowerSeries ℤ := (1-X)*growthV + X^2*growthV*growthJ 0 -
    X^4*positiveDen 2*(growthV-growthBase) - growthFloor

def baseQ : PowerSeries ℤ := (1-X^4)*growthD1*(1-X^2)*(1-X)

theorem baseClear :
    baseExpr * baseQ =
    ((1-X)*vNum*growthD1 + X^2*vNum*growthN1) * (1-X^2)*(1-X) -
    X^4*(X^8+X^15)*growthD1*(1-X) -
    ((1-X)^2+X^5)*(1-X^4)*growthD1*(1-X^2) := by
  have ec : growthFloor*(1-X) = (1-X)^2+X^5 := by
    unfold growthFloor
    linear_combination (X^5)*denCancel 1 (by decide)
  have ed : (growthV-growthBase)*(1-X^4) = X^8+X^15 := by
    rw [sub_mul, clearV, vNum]
    ring
  unfold baseExpr baseQ
  rw [← ec, ← ed, ← clearV, ← growth_clear_one]
  linear_combination -(X^4*(growthV-growthBase)*(1-X^4)*growthD1*(1-X)) * denCancel 2 (by decide)

theorem growth_base_bound : PositivePart baseExpr := by
  have hu : IsUnit baseQ := by
    rw [isUnit_iff_constantCoeff]
    simp [baseQ, growthD1, growthQ, growthT1]
  apply clearPositive hu [2,12] [0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, -2, 5, 4, 2, 0, 0, 2, 3, 0, 4, 4, 4, 6, -1, 0, 0, 4, 4, 2, 1, -2] 4
    (by simp) (by decide) _ (by decide)
  rw [baseClear]
  simp only [baseQ, growthD1, growthN1, growthT1, growthQ, growthNum, vNum, growthBase,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, polySeries, map_zero, map_one,
    map_neg, map_ofNat]
  ring

def growthT2 : PowerSeries ℤ := (1-X^8)*(1-X^6)
def growthN2 := growthNum 4 ((1+X)*(1+X^3)) growthT2
def growthD2 := growthQ 4 growthT2

def growthT3 : PowerSeries ℤ := (1-X^10)*(1-X^12)*(1-X^8)
def growthN3 := growthNum 6 ((1+X)*((1+X^3)*(1+X^5))) growthT3
def growthD3 := growthQ 6 growthT3

theorem growth_clear_two : growthJ 1 * growthD2 = growthN2 := by
  apply growth_clear
  simp [shaped, stripped, oddRest, denRest, growthT2]
  linear_combination ((1+X)*(1+X^3)) *
    (denCancel 8 (by decide) + ((1-X^8)*positiveDen 8)*denCancel 6 (by decide))

theorem growth_clear_three : growthJ 2 * growthD3 = growthN3 := by
  apply growth_clear
  simp [shaped, stripped, oddRest, denRest, growthT3, Finset.prod_range_succ]
  linear_combination ((1+X)*(1+X^3)*(1+X^5)) *
    (denCancel 10 (by decide) + ((1-X^10)*positiveDen 10)*denCancel 12 (by decide) +
      ((1-X^10)*positiveDen 10*(1-X^12)*positiveDen 12)*denCancel 8 (by decide))

theorem clearWeight (w j q u v : PowerSeries ℤ)
    (hw : w * (1-X^4) = u) (hj : j * q = v) :
    w*j*((1-X^4)*q) = u*v := by
  rw [← hw, ← hj]
  ring

theorem secondV : PositivePart (growthV * growthJ 1) := by
  have hu : IsUnit ((1-X^4)*growthD2) := by
    rw [isUnit_iff_constantCoeff]
    simp [growthD2, growthQ, growthT2]
  apply clearPositive hu [10,8,12] [1, 0, 0, 3, 1, 4, 5, 2, 6, 5, 4, 5, 5, 4, 8, 3, 2, 9, 5, 8, 7, 11, 12, 8, 8, 14, 11, 5, 13, 5, 2, 2, -1, -2, 0, -3, -4, 2, -5, -5, 0, 0, -2, 0, 2] 4
    (by simp) (by decide) _ (by decide)
  rw [clearWeight _ _ _ _ _ clearV growth_clear_two]
  simp only [growthD2, growthN2, growthT2, growthQ, growthNum, vNum, growthBase,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, polySeries, map_zero, map_one,
    map_neg, map_ofNat]
  ring

theorem secondW : PositivePart (positiveDen 4 * growthJ 1) := by
  have hu : IsUnit ((1-X^4)*growthD2) := by
    rw [isUnit_iff_constantCoeff]
    simp [growthD2, growthQ, growthT2]
  apply clearPositive hu [10,8,12] [1, 0, 1, 2, 3, 5, 6, 7, 8, 10, 9, 10, 8, 9, 8, 4, 2, 2, 2, -2, -3, -2, 0, -5, -5, 0, 0, -2, 0, 2] 4
    (by simp) (by decide) _ (by decide)
  rw [clearWeight _ _ _ _ _ (show positiveDen 4 * (1-X^4) = 1 by rw [mul_comm, denCancel 4 (by decide)]) growth_clear_two]
  simp only [growthD2, growthN2, growthT2, growthQ, growthNum,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, polySeries, map_zero, map_one,
    map_neg, map_ofNat]
  ring

theorem thirdV : PositivePart (growthV * growthJ 2) := by
  have hu : IsUnit ((1-X^4)*growthD3) := by
    rw [isUnit_iff_constantCoeff]
    simp [growthD3, growthQ, growthT3]
  apply clearPositive hu [14,8,10,12] [1, 0, 0, 2, 1, 4, 3, 2, 3, 3, 7, 5, 3, 1, 3, 6, 8, 3, 2, 3, 6, 10, 6, 8, 4, 10, 8, 8, 6, 3, 1, 1, 5, -2, -4, -9, -3, -2, -1, -7, -6, 0, 1, 3, 0, -2, -2, 6, 4, 2, -2, -2, 2, 2, 0, -2] 3
    (by simp) (by decide) _ (by decide)
  rw [clearWeight _ _ _ _ _ clearV growth_clear_three]
  simp only [growthD3, growthN3, growthT3, growthQ, growthNum, vNum, growthBase,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, polySeries, map_zero, map_one,
    map_neg, map_ofNat]
  ring

theorem thirdW : PositivePart (positiveDen 4 * growthJ 2) := by
  have hu : IsUnit ((1-X^4)*growthD3) := by
    rw [isUnit_iff_constantCoeff]
    simp [growthD3, growthQ, growthT3]
  apply clearPositive hu [14,8,10,12] [1, 0, 1, 1, 3, 4, 5, 5, 5, 7, 9, 10, 6, 5, 3, 7, 5, 3, -3, -4, -3, -2, -2, -5, -5, -6, -2, -1, 3, 0, -2, -2, 4, 6, 2, -2, -2, 2, 2, 0, -2] 3
    (by simp) (by decide) _ (by decide)
  rw [clearWeight _ _ _ _ _ (show positiveDen 4 * (1-X^4) = 1 by rw [mul_comm, denCancel 4 (by decide)]) growth_clear_three]
  simp only [growthD3, growthN3, growthT3, growthQ, growthNum,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, polySeries, map_zero, map_one,
    map_neg, map_ofNat]
  ring

end
end Tripod
