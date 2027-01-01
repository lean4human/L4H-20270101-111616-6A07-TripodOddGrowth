import Tripod.SmallGrowth
namespace Tripod
open PowerSeries
noncomputable section

def kernel (s y z a inv alt : PowerSeries ℤ) : PowerSeries ℤ :=
  s*(1-X+a) + 2*X*y*inv + X^3*z*alt

structure Envelope (s y z m : PowerSeries ℤ) : Prop where
  first : PositivePart (s*(1-X) + 2*X*y + X^3*z)
  second : PositivePart (s + 2*X*y - X^4*z)
  lower : PositivePart (m+z)
  upper : PositivePart (m-z)
  double : PositivePart (2*y-X^4*m)
  rising : PositivePart ((1-X)*m)

theorem tailKernel (y z m a inv alt r t : PowerSeries ℤ)
    (hi : (1-a)*inv = 1) (ha : (1+X*a)*alt = 1)
    (hr : (1-X^2*a^2)*r = 1) (ht : (1-X*a)*t = 1) :
    2*y*inv + X^4*z*alt =
      (2*y-X^4*m)*inv + X^4*((m+z)+X*a*(m-z))*r + X^4*a*((1-X)*m)*inv*t := by
  have eq : alt = (1-X*a)*r := by
    linear_combination ((1-X*a)*r)*ha - alt*hr
  rw [eq]
  have eq' : t = (1+X*a)*r := by
    linear_combination ((1+X*a)*r)*ht - t*hr
  linear_combination (X^4*m) * (t*hi - inv*ht + eq')

theorem kernelExpand (s y z a inv alt : PowerSeries ℤ)
    (hi : (1-a)*inv = 1) (ha : (1+X*a)*alt = 1) :
    kernel s y z a inv alt =
      (s*(1-X)+2*X*y+X^3*z) + a*(s+2*X*y-X^4*z) +
      X*a^2*(2*y*inv + X^4*z*alt) := by
  unfold kernel
  linear_combination (2*X*y*(1+a))*hi + (X^3*z*(1-X*a))*ha

theorem kernel_positive {s y z m : PowerSeries ℤ} (e : Envelope s y z m) (j : ℕ)
    (hj : 0 < j) (alt : PowerSeries ℤ) (ha : (1+X*X^j)*alt = 1) :
    PositivePart (kernel s y z (X^j) (positiveDen j) alt) := by
  have hi := denCancel j hj
  have hr : (1-X^2*(X^j)^2)*positiveDen (2+j*2) = 1 := by
    rw [← pow_mul, ← pow_add, denCancel _ (by omega)]
  have ht : (1-X*X^j)*positiveDen (j+1) = 1 := by
    rw [← pow_succ', denCancel _ (by omega)]
  rw [kernelExpand _ _ _ _ _ _ hi ha, tailKernel y z m _ _ _ _ _ hi ha hr ht]
  have pa := positivePower j
  have pi := denPositive j hj
  apply positiveAdd (positiveAdd e.first (positiveMul pa e.second))
  rw [pow_two (X^j : PowerSeries ℤ)]
  apply positiveMul (positiveMul positiveX (positiveMul pa pa))
  exact positiveAdd (positiveAdd (positiveMul e.double pi)
    (positiveMul (positiveMul (positivePower 4)
      (positiveAdd e.lower (positiveMul (positiveMul positiveX pa) e.upper)))
      (denPositive _ (by omega))))
    (positiveMul (positiveMul (positiveMul (positiveMul (positivePower 4) pa) e.rising)
      pi) (denPositive _ (by omega)))

end
end Tripod
