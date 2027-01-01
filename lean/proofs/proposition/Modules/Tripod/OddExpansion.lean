import Tripod.Bounds
import Tripod.Growth

namespace Tripod
open PowerSeries
noncomputable section

def stair (a h : ℕ) : PowerSeries ℤ :=
  X^(h*(a+h)) * ∏ i ∈ Finset.range h, positiveDen (2*i+2)

def stairs (a m : ℕ) : PowerSeries ℤ :=
  ∑ h ∈ Finset.range (m+1), stair a h

theorem stair_shift (a h : ℕ) :
    stair a h - stair (a+2) h =
      X^(a+1) * stair (a+2) (h-1) * (if h = 0 then 0 else 1) := by
  cases h with
  | zero => simp [stair]
  | succ h =>
    simp only [Nat.add_sub_cancel, stair, Finset.prod_range_succ, Nat.succ_ne_zero, ite_false, mul_one,
      show (h+1)*(a+2+(h+1)) = (h+1)*(a+(h+1)) + (2*h+2) by ring,
      show (h+1)*(a+(h+1)) = a+1+h*(a+2+h) by ring, pow_add]
    linear_combination
      (X^(a+1) * X^(h*(a+2+h)) *
       ∏ i ∈ Finset.range h, positiveDen (2*i+2)) * denCancel (2*h+2) (by omega)

theorem stairs_shift (a m : ℕ) :
    stairs a (m+1) = (1+X^(a+1)) * stairs (a+2) (m+1) -
      X^(a+1) * stair (a+2) (m+1) := by
  have eq : stairs a (m+1) - stairs (a+2) (m+1) = X^(a+1) * stairs (a+2) m := by
    unfold stairs
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ', Finset.mul_sum]
    simp only [stair_shift, Nat.succ_ne_zero, ite_false, ite_true, mul_zero, add_zero,
      Nat.add_sub_cancel, mul_one]
  rw [show stairs (a+2) (m+1) = stairs (a+2) m + stair (a+2) (m+1) from
    Finset.sum_range_succ _ _] at eq ⊢
  linear_combination eq

def oddTail (a j : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range j, (1 + X^(2*i+a+1))

theorem odd_approx (m a j : ℕ) (hj : m ≤ 2*j+a) :
    X^(m+1) ∣ oddTail a j - stairs a (m+1) := by
  induction j generalizing a with
  | zero =>
    rw [oddTail, Finset.prod_range_zero, stairs, Finset.sum_range_succ',
      show stair a 0 = 1 by simp [stair]]
    rw [show ∀ s : PowerSeries ℤ, 1 - (s+1) = -s by intro; ring]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    simp only [Nat.mul_zero, Nat.zero_add] at hj
    nlinarith
  | succ j ih =>
    have step : oddTail a (j+1) = (1+X^(a+1)) * oddTail (a+2) j := by
      unfold oddTail
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.mul_zero, Nat.zero_add,
        show ∀ i : ℕ, 2*(i+1)+a+1=2*i+(a+2)+1 by intro i; omega]
    rw [step, stairs_shift,
      show ∀ u v w : PowerSeries ℤ, u*v-(u*w-X^(a+1)*stair (a+2) (m+1)) =
        u*(v-w)+X^(a+1)*stair (a+2) (m+1) by intros; ring]
    apply dvd_add (dvd_mul_of_dvd_right (ih (a+2) (by omega)) _)
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow
    nlinarith

theorem growthOddBridge (f : PowerSeries ℤ) (n j : ℕ) (hj : n ≤ 2*j+2) :
    coeff n (segment growthFactors 0 (2*(j+1)+1) * f) =
    coeff n (((1+X)*f) * stairs 2 (n+1)) := by
  rw [oddBridge _ growthFactorCancel _ _ _ (by omega)]
  apply vanishTail
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (odd_approx n 2 j hj) _

def reducedStair (h : ℕ) : PowerSeries ℤ :=
  X^(h*(h+2)) * ∏ i ∈ Finset.range (h-1), positiveDen (2*i+4)

theorem removeFirstDen (h : ℕ) (hh : 0 < h) :
    (1-X^2)*stair 2 h = reducedStair h := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  unfold stair reducedStair
  rw [Finset.prod_range_succ']
  simp only [Nat.mul_zero, Nat.zero_add, Nat.succ_eq_add_one, Nat.add_sub_cancel,
    show ∀ i : ℕ, 2*(i+1)+2=2*i+4 by intro; omega,
    show ∀ j : ℕ, (j+1)*(2+(j+1))=(j+1)*(j+1+2) by intro; ring]
  linear_combination (X^((j+1)*(j+1+2)) *
    ∏ i ∈ Finset.range j, positiveDen (2*i+4)) * denCancel 2 (by decide)

def growthBase : PowerSeries ℤ := 1-X^2+X^3

theorem stairBase (m : ℕ) :
    (1-X^2)*stairs 2 (m+1) = growthBase +
      ∑ i ∈ Finset.range m, reducedStair (i+2) := by
  unfold stairs
  rw [Finset.mul_sum, Finset.sum_range_succ']
  rw [show stair 2 0 = 1 by simp [stair], Finset.sum_range_succ']
  have eq : ∀ i : ℕ, (1-X^2)*stair 2 (i+1) = reducedStair (i+1) :=
    fun i => removeFirstDen _ (by omega)
  have h : reducedStair 1 = X^3 := by simp [reducedStair]
  simp only [eq, h]
  unfold growthBase
  ring

theorem reducedStairPositive (h : ℕ) : PositivePart (reducedStair h) := by
  unfold reducedStair
  apply positiveMul (positivePower _)
  induction (h-1) with
  | zero => simp [positiveOne]
  | succ m ih =>
    rw [Finset.prod_range_succ]
    exact positiveMul ih (denPositive _ (by omega))

def growthV : PowerSeries ℤ := growthBase + (X^8+X^15)*positiveDen 4

def growthZ (m : ℕ) : PowerSeries ℤ :=
  X^21 * positiveDen 4 * positiveDen 6 +
    ∑ i ∈ Finset.range m, reducedStair (i+4)

theorem stairs_split (m : ℕ) :
    (1-X^2)*stairs 2 (m+2+1) = growthV + growthZ m := by
  rw [stairBase, Finset.sum_range_succ', Finset.sum_range_succ']
  have h2 : reducedStair 2 = X^8 * positiveDen 4 := by simp [reducedStair]
  have h3 : reducedStair 3 = X^15 * (positiveDen 4 * positiveDen 6) := by
    simp [reducedStair, Finset.prod_range_succ]
  simp only [Nat.zero_add, h2, h3, growthV, growthZ,
    show ∀ i : ℕ, i+1+1+2=i+4 by intro; omega]
  linear_combination (X^15 * positiveDen 4) * denCancel 6 (by decide)

theorem growthZ_positive (m : ℕ) : PositivePart (growthZ m) := by
  apply positiveAdd (positiveMul (positiveMul (positivePower _) (denPositive _ (by decide)))
    (denPositive _ (by decide)))
  induction m with
  | zero => simpa using positiveZero
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact positiveAdd ih (reducedStairPositive _)

theorem reduced_remove (i : ℕ) :
    PositivePart ((1-X^4) * reducedStair (i+4)) := by
  unfold reducedStair
  rw [show i+4-1=i+2+1 by omega, Finset.prod_range_succ']
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [← mul_assoc, mul_comm _ (positiveDen 4), ← mul_assoc _ (positiveDen 4), mul_right_comm (1-X^4) _ (positiveDen 4), denCancel 4 (by decide), one_mul]
  apply positiveMul (positivePower _)
  induction (i+2) with
  | zero => simpa using positiveOne
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact positiveMul ih (denPositive _ (by omega))

theorem growthZ_remove (m : ℕ) : PositivePart ((1-X^4) * growthZ m) := by
  unfold growthZ
  rw [mul_add, Finset.mul_sum, ← mul_assoc, ← mul_assoc, mul_right_comm (1-X^4) (X^21),
    denCancel 4 (by decide), one_mul]
  apply positiveAdd (positiveMul (positivePower _) (denPositive _ (by decide)))
  induction m with
  | zero => simpa using positiveZero
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact positiveAdd ih (reduced_remove _)

theorem reduced_next (i : ℕ) :
    reducedStair (i+3) =
      X^(2*i+7) * reducedStair (i+2) * positiveDen (2*i+6) := by
  simp only [reducedStair, show i+3-1=i+1+1 by omega, show i+2-1=i+1 by omega,
    Finset.prod_range_succ _ (i+1), show 2*(i+1)+4=2*i+6 by omega,
    show (i+3)*(i+3+2) = 2*i+7+(i+2)*(i+2+2) by ring, pow_add]
  ring

theorem geometric_compare (i : ℕ) :
    PositivePart (positiveDen 2 - X^(2*i+4)*positiveDen (2*i+6)) := by
  let p : PowerSeries ℤ := ∑ j ∈ Finset.range (i+2), X^(2*j)
  have ht : (1-X^2)*p = 1-X^(2*i+4) := by
    unfold p
    rw [show 2*i+4=2*(i+2) by omega]
    induction (i+2) with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]
      ring
  have he : positiveDen 2 - X^(2*i+4)*positiveDen (2*i+6) = p*positiveDen (2*i+6) := by
    have h : (1-X^2) * (positiveDen 2 - X^(2*i+4)*positiveDen (2*i+6)) =
        (1-X^2) * (p * positiveDen (2*i+6)) := by
      rw [← mul_assoc _ p, ht]
      linear_combination denCancel 2 (by decide) - denCancel (2*i+6) (by omega)
    apply_fun (fun v => positiveDen 2 * v) at h
    simpa only [← mul_assoc, mul_comm (positiveDen 2) (1-X^2), denCancel 2 (by decide), one_mul] using h
  rw [he]
  apply positiveMul _ (denPositive _ (by omega))
  unfold p
  induction (i+2) with
  | zero => simpa using positiveZero
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact positiveAdd ih (positivePower _)

theorem stair_compare (i : ℕ) :
    PositivePart (X^4 * positiveDen 2 * reducedStair (i+2) - X * reducedStair (i+3)) := by
  rw [reduced_next, show 2*i+7=3+(2*i+4) by omega, pow_add]
  convert positiveMul (positiveMul (positivePower 4) (geometric_compare i))
    (reducedStairPositive (i+2)) using 1
  ring

theorem growth_shift (m : ℕ) :
    PositivePart (X^4 * positiveDen 2 * (growthV + growthZ m - growthBase) -
      X * growthZ m) := by
  have sub : growthV + growthZ m - growthBase =
      ∑ i ∈ Finset.range (m+2), reducedStair (i+2) := by
    rw [← stairs_split, stairBase, add_comm, add_sub_cancel_right]
  have h : PositivePart (X^4 * positiveDen 2 *
      (∑ i ∈ Finset.range (m+1), reducedStair (i+2)) -
      X * (∑ i ∈ Finset.range (m+1), reducedStair (i+3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    induction (m+1) with
    | zero => simpa using positiveZero
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact positiveAdd ih (stair_compare j)
  have h' := positiveAdd h (positiveMul (positiveMul (positivePower 4)
    (denPositive 2 (by decide))) (reducedStairPositive (m+1+2)))
  have h'' := positiveMul positiveX (positiveMul (positivePower 15) (denPositive 4 (by decide)))
  rw [sub, Finset.sum_range_succ]
  rw [Finset.sum_range_succ' (fun i => reducedStair (i+3)) m] at h'
  have h3 : reducedStair 3 = X^15 * (positiveDen 4 * positiveDen 6) := by
    simp [reducedStair, Finset.prod_range_succ]
  simp only [Nat.zero_add, h3, show ∀ i : ℕ, i+1+3=i+4 by intro; omega] at h'
  unfold growthZ
  convert positiveAdd h' h'' using 1
  linear_combination (X^16 * positiveDen 4) * denCancel 6 (by decide)

end
end Tripod
