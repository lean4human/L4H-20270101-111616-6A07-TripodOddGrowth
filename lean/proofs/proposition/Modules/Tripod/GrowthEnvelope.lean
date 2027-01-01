import Tripod.GrowthKernel
namespace Tripod
open PowerSeries
noncomputable section

def fourOdd : PowerSeries ℤ := (1+X)*(1+X^3)*(1+X^5)*(1+X^7)
def envS (w : PowerSeries ℤ) := w*fourOdd
def envY (w d : PowerSeries ℤ) := (1+X)*w*(fourOdd-d)
def envZ (w d : PowerSeries ℤ) := (1+X)*w*(fourOdd-2*d)

def vBound : PowerSeries ℤ := 2+2*X^4+4*X^8+8*X^15+4*X^19
def wBound : PowerSeries ℤ := 4+6*X^4

theorem boundFour (p : PowerSeries ℤ) :
    p * positiveDen 1 * (1-X^4) = p * (1+X+X^2+X^3) := by
  linear_combination (p*(1+X+X^2+X^3))*denCancel 1 (by decide)

theorem boundRise (p : PowerSeries ℤ) : (1-X)*(p * positiveDen 1) = p := by
  linear_combination p * denCancel 1 (by decide)
theorem envv1 : Envelope (envS (growthV)) (envY (growthV) 1) (envZ (growthV) 1)
    (vBound * positiveDen 1) := by
  have hw := clearV
  constructor
  · apply lift_periodic _ [] [1,0,0,3,0,4,5,0,7,2,3,6,1,6,3,6,6,5,9,5,9,8,8,11,9,11,9,8,7,5,5,4,4,3,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_zero, map_one, map_ofNat]
    unfold vNum growthBase at hw
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))*(1-X)+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-1)+X^3*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1))*hw
  · apply lift_periodic _ [] [1,1,1,3,2,3,2,0,3,2,4,2,1,4,2,4,4,6,6,4,5,4,6,6,6,6,3,2,1,1,1,1,2,1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_zero, map_one, map_ofNat, map_neg]
    unfold vNum growthBase at hw
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-1)-X^4*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1))*hw
  · apply lift_periodic _ [] [1,2,4,2,4,4,1,4,5,5,5,5,2,1,2,8,11,11,9,8,6,7,8,3,4,3,2,2,2,1,1,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [add_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat]
    unfold vBound
    unfold vNum growthBase at hw
    linear_combination ((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1))*hw
  · apply lift_periodic _ [] [3,2,0,2,0,0,3,0,3,3,3,3,-2,-1,-2,8,5,5,7,0,2,1,0,-3,-4,-3,-2,-2,-2,-1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_zero, map_one, map_ofNat, map_neg]
    unfold vBound
    unfold vNum growthBase at hw
    linear_combination (-((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1)))*hw
  · apply lift_periodic _ [] [0,2,2,0,2,0,-2,2,0,2,0,0,0,-2,0,-2,8,6,2,0,-4,-2,0,2,4,2,0,4,4,2,2,4,2] 4 (by simp) (by decide) _ (by decide)
    unfold envY
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, mul_assoc _ (vBound * positiveDen 1), boundFour]
    unfold fourOdd
    simp only [polySeries, map_zero, map_ofNat, map_neg]
    unfold vBound
    unfold vNum growthBase at hw
    linear_combination (2*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-1))*hw
  · rw [boundRise]
    apply lift_periodic _ [] [2,-2,0,0,2,-2,0,0,4,-4,0,0,0,0,0,8,-8,0,0,4,-4] 1 (by simp) (by decide) _ (by decide)
    simp only [List.map_nil, List.prod_nil, mul_one, vBound, polySeries, map_zero,
      map_neg, map_ofNat]
    ring

theorem envv0 : Envelope (envS (growthV)) (envY (growthV) 0) (envZ (growthV) 0)
    (vBound * positiveDen 1) := by
  have hw := clearV
  constructor
  · apply lift_periodic _ [] [1,2,2,3,2,2,3,2,5,4,5,6,3,6,3,6,8,7,11,7,9,8,8,11,9,11,9,8,7,5,5,4,4,3,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat]
    unfold vNum growthBase at hw
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))*(1-X)+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-0)+X^3*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0))*hw
  · apply lift_periodic _ [] [1,3,3,1,0,1,2,2,3,4,4,2,1,2,2,4,6,8,6,2,3,4,6,6,6,6,3,2,1,1,1,1,2,1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_zero, map_one, map_ofNat, map_neg]
    unfold vNum growthBase at hw
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-0)-X^4*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0))*hw
  · apply lift_periodic _ [] [3,4,2,2,4,2,3,4,5,7,5,5,2,1,2,10,13,11,9,8,6,7,8,3,4,3,2,2,2,1,1,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [add_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat]
    unfold vBound
    unfold vNum growthBase at hw
    linear_combination ((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0))*hw
  · apply lift_periodic _ [] [1,0,2,2,0,2,1,0,3,1,3,3,-2,-1,-2,6,3,5,7,0,2,1,0,-3,-4,-3,-2,-2,-2,-1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_zero, map_one, map_ofNat, map_neg]
    unfold vBound
    unfold vNum growthBase at hw
    linear_combination (-((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0)))*hw
  · apply lift_periodic _ [] [2,4,0,0,2,-2,0,2,0,4,0,0,0,-2,0,0,10,6,2,0,-4,-2,0,2,4,2,0,4,4,2,2,4,2] 4 (by simp) (by decide) _ (by decide)
    unfold envY
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, mul_assoc _ (vBound * positiveDen 1), boundFour]
    unfold fourOdd
    simp only [polySeries, map_zero, map_ofNat, map_neg]
    unfold vBound
    unfold vNum growthBase at hw
    linear_combination (2*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-0))*hw
  · rw [boundRise]
    apply lift_periodic _ [] [2,-2,0,0,2,-2,0,0,4,-4,0,0,0,0,0,8,-8,0,0,4,-4] 1 (by simp) (by decide) _ (by decide)
    simp only [List.map_nil, List.prod_nil, mul_one, vBound, polySeries, map_zero,
      map_neg, map_ofNat]
    ring

theorem envw0 : Envelope (envS (positiveDen 4)) (envY (positiveDen 4) 0) (envZ (positiveDen 4) 0)
    (wBound * positiveDen 1) := by
  have hw := show positiveDen 4 * (1-X^4) = 1 by rw [mul_comm, denCancel 4 (by decide)]
  constructor
  · apply lift_periodic _ [] [1,2,3,4,4,5,5,6,7,7,8,7,7,6,5,5,4,4,3,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat]
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))*(1-X)+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-0)+X^3*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0))*hw
  · apply lift_periodic _ [] [1,3,4,3,2,3,4,4,4,5,5,3,2,2,2,1,1,2,1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat, map_neg]
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-0)-X^4*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0))*hw
  · apply lift_periodic _ [] [5,6,5,5,8,8,8,8,3,3,2,2,2,2,1,1,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [add_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat]
    unfold wBound
    linear_combination ((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0))*hw
  · apply lift_periodic _ [] [3,2,3,3,4,4,4,4,-3,-3,-2,-2,-2,-2,-1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat, map_neg]
    unfold wBound
    linear_combination (-((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*0)))*hw
  · apply lift_periodic _ [] [2,4,2,2,0,0,0,0,0,0,-2,-2,4,4,2,2,4,2] 4 (by simp) (by decide) _ (by decide)
    unfold envY
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, mul_assoc _ (wBound * positiveDen 1), boundFour]
    unfold fourOdd
    simp only [polySeries, map_zero, map_ofNat, map_neg]
    unfold wBound
    linear_combination (2*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-0))*hw
  · rw [boundRise]
    apply lift_periodic _ [] [4,-4,0,0,6,-6] 1 (by simp) (by decide) _ (by decide)
    simp only [List.map_nil, List.prod_nil, mul_one, wBound, polySeries, map_zero,
      map_neg, map_ofNat]
    ring

theorem envw1 : Envelope (envS (positiveDen 4)) (envY (positiveDen 4) 1) (envZ (positiveDen 4) 1)
    (wBound * positiveDen 1) := by
  have hw := show positiveDen 4 * (1-X^4) = 1 by rw [mul_comm, denCancel 4 (by decide)]
  constructor
  · apply lift_periodic _ [] [1,0,1,2,2,5,5,6,7,7,8,7,7,6,5,5,4,4,3,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_zero, map_one, map_ofNat]
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))*(1-X)+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-1)+X^3*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1))*hw
  · apply lift_periodic _ [] [1,1,2,3,4,5,4,4,4,5,5,3,2,2,2,1,1,2,1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envS envY envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat, map_neg]
    linear_combination (((1+X)*(1+X^3)*(1+X^5)*(1+X^7))+2*X*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-1)-X^4*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1))*hw
  · apply lift_periodic _ [] [3,4,5,5,8,8,8,8,3,3,2,2,2,2,1,1,2,1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [add_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat]
    unfold wBound
    linear_combination ((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1))*hw
  · apply lift_periodic _ [] [5,4,3,3,4,4,4,4,-3,-3,-2,-2,-2,-2,-1,-1,-2,-1] 4 (by simp) (by decide) _ (by decide)
    unfold envZ
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, boundFour]
    unfold fourOdd
    simp only [polySeries, map_one, map_ofNat, map_neg]
    unfold wBound
    linear_combination (-((1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-2*1)))*hw
  · apply lift_periodic _ [] [0,2,2,2,0,0,0,0,0,0,-2,-2,4,4,2,2,4,2] 4 (by simp) (by decide) _ (by decide)
    unfold envY
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [sub_mul, mul_assoc _ (wBound * positiveDen 1), boundFour]
    unfold fourOdd
    simp only [polySeries, map_zero, map_ofNat, map_neg]
    unfold wBound
    linear_combination (2*(1+X)*(((1+X)*(1+X^3)*(1+X^5)*(1+X^7))-1))*hw
  · rw [boundRise]
    apply lift_periodic _ [] [4,-4,0,0,6,-6] 1 (by simp) (by decide) _ (by decide)
    simp only [List.map_nil, List.prod_nil, mul_one, wBound, polySeries, map_zero,
      map_neg, map_ofNat]
    ring

end
end Tripod
