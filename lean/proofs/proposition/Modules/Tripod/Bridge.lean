import Mathlib.RingTheory.PowerSeries.Inverse
import Tripod.Pair
import Tripod.Product
import Tripod.Row
import Tripod.Series

namespace Tripod

open PowerSeries

theorem hasDen (n : ℕ) (h : 0 < n) : ∃ v : PowerSeries ℤ, (1-X^n) * v = 1 := by
      apply IsUnit.exists_right_inv
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, constantCoeff_X,
        zero_pow h.ne', sub_zero]
      exact isUnit_one

noncomputable def positiveDen (n : ℕ) : PowerSeries ℤ :=
  if h : 0 < n then Classical.choose (hasDen n h)
  else 1

theorem denCancel (n : ℕ) (h : 0 < n) :
    (1-X^n) * positiveDen n = 1 := by
  unfold positiveDen
  rw [dite_eq_left h]
  exact Classical.choose_spec (hasDen n h)

theorem denPositive (n : ℕ) (h : 0 < n) : PositivePart (positiveDen n) :=
  positiveGeom n h _ (denCancel n h)

noncomputable def sideInv (i : ℕ) : PowerSeries ℤ :=
  rescale (-1 : ℤ) (positiveDen (i+1))

theorem sideCancel (i : ℕ) :
    (1 - (-X)^(i+1)) * sideInv i = 1 := by
  have h := congrArg (rescale (-1 : ℤ)) (denCancel (i+1) (by omega))
  rw [map_mul, map_sub, map_one, map_pow, rescale_neg_one_X] at h
  exact h

theorem segmentStep (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1) (i : ℕ) :
    (1 + (-X)^(i+1)) * segment g 0 (i+1) = segment g 0 i := by
  simp only [segment, Finset.prod_range_succ, Nat.zero_add]
  rw [mul_left_comm, unit, mul_one]

noncomputable def halfSum (g : ℕ → PowerSeries ℤ) (N : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ Finset.range N, (-X)^i * (2-segment g 0 i) * sideInv i

theorem degreeReduce (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1) (n : ℕ) :
    coeff n (truncated (-X) g (n+1)) =
      coeff n (segment g 0 (n+1) * halfSum g (n+1)) := by
  apply vanishTail
  have h := reduceDouble (-X) g unit sideInv sideCancel (n+1)
  rw [neg_pow, mul_comm] at h
  exact dvd_trans (dvd_mul_right _ _) h

theorem extendCutoff (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1) (n t : ℕ) :
    coeff n (segment g 0 (n+1) * halfSum g (n+1)) =
      coeff n (segment g 0 (n+1+t) * halfSum g (n+1+t)) := by
  symm
  apply vanishTail
  have h := segmentSmall (-X) g unit (n+1) t
  rw [neg_pow] at h
  have d : (X : PowerSeries ℤ)^(n+1) ∣ segment g (n+1) t - 1 :=
    dvd_trans (dvd_mul_left _ _) h
  have e : (X : PowerSeries ℤ)^(n+1) ∣ halfSum g (n+1+t) - halfSum g (n+1) := by
    unfold halfSum
    rw [Finset.sum_range_add, add_sub_cancel_left]
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    rw [neg_pow, pow_add X (n+1) i]
    exact dvd_mul_of_dvd_right (dvd_mul_right ((X : PowerSeries ℤ)^(n+1)) (X^i)) _
  rw [segmentJoin, show ∀ a b c d : PowerSeries ℤ, a*b*c-a*d=a*((b-1)*c+(c-d)) by
    intros; ring]
  apply dvd_mul_of_dvd_right
  exact dvd_add (dvd_mul_of_dvd_left d _) e

theorem signedReduction (f : PowerSeries ℤ) (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + X^(i+1)) * g (i+1) = 1)
    (n : ℕ) (hf : f = truncated X g (n+1)) :
    (-1 : ℤ)^n * coeff n f =
      coeff n (segment (fun i => rescale (-1 : ℤ) (g i)) 0 (2*n+1) *
        halfSum (fun i => rescale (-1 : ℤ) (g i)) (2*n+1)) := by
  have step (i : ℕ) :
      (1 + (-X)^(i+1)) * rescale (-1 : ℤ) (g (i+1)) = 1 := by
    simpa only [map_mul, map_add, map_one, map_pow, rescale_neg_one_X] using
      congrArg (rescale (-1 : ℤ)) (unit i)
  rw [← coeff_rescale, hf]
  have eq : rescale (-1 : ℤ) (truncated X g (n+1)) =
      truncated (-X) (fun i => rescale (-1 : ℤ) (g i)) (n+1) := by
    simp only [truncated, segment, map_sum, map_mul, map_pow, map_prod, rescale_neg_one_X]
  rw [eq, degreeReduce _ step, extendCutoff _ step n n, show n+1+n=2*n+1 by omega]

theorem ignoreEven (f : PowerSeries ℤ) (n j k : ℕ) (hn : n ≤ 2*j) :
    coeff n (f * ∏ i ∈ Finset.range k, (1 - X^(2*(j+i+1)))) = coeff n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_sub, mul_one, map_sub,
      coeff_mul_X_pow', ite_eq_right (by omega : ¬2*(j+k+1) ≤ n), sub_zero, ih]

theorem oddBridge (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1)
    (f : PowerSeries ℤ) (n j : ℕ) (hn : n ≤ 2*(j+1)) :
    coeff n (segment g 0 (2*(j+1)+1) * f) =
      coeff n (((1+X) * f) * ∏ i ∈ Finset.range j, (1 + X^(2*i+3))) := by
  have he := evenDecomposition X (segment g 0) (by simp [segment]) (segmentStep g unit)
    (fun i => ⟨positiveDen (i+1), denCancel _ (by omega)⟩) (j+1)
  have odd : oddFactorsThrough (X : PowerSeries ℤ) (j+1) =
      (1+X) * ∏ i ∈ Finset.range j, (1 + X^(2*i+3)) := by
    unfold oddFactorsThrough
    rw [Finset.prod_range_succ']
    simp only [Nat.mul_zero, Nat.zero_add, pow_one, Nat.mul_succ, Nat.add_assoc]
    rw [mul_comm]
  have tail : (1 + (-X : PowerSeries ℤ)^(2*(j+1)+1)) *
      segment g 0 (2*(j+1)+1) = segment g 0 (2*(j+1)) :=
    segmentStep g unit _
  have trim : coeff n (segment g 0 (2*(j+1)+1) * f) =
      coeff n (segment g 0 (2*(j+1)) * f) := by
    rw [← tail, mul_assoc, add_mul, one_mul, map_add, neg_pow, mul_assoc,
      mul_left_comm ((-1 : PowerSeries ℤ) ^ _), coeff_X_pow_mul',
      ite_eq_right (by omega : ¬2*(j+1)+1 ≤ n), add_zero]
  rw [trim, ← ignoreEven _ n (j+1) (j+1) hn]
  unfold evenTail at he
  rw [mul_right_comm, he, odd, mul_right_comm]

theorem halfBoundaries (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1)
    (n : ℕ) (hn : 0 < n) : coeff 0 ((1+X) * halfSum g (2*n+1)) = 1 ∧
      coeff 1 ((1+X) * halfSum g (2*n+1)) = -1 := by
  have nonzero (m : ℕ) (hm : 0 < m) : X^2 ∣
      (1+X) * halfSum g (2*m+1) - (1-X) := by
    rw [halfSum, pairedSum X (segment g 0) sideInv (by simp [segment])
      (segmentStep g unit) sideCancel m, add_assoc, add_sub_cancel_left]
    apply dvd_add
    · apply Finset.dvd_sum
      intro i _
      apply dvd_mul_of_dvd_left
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hh := X_pow_dvd_iff.mp (nonzero n (by omega))
  have zero := hh 0 (by omega)
  have one := hh 1 (by omega)
  simp only [map_sub, coeff_one, coeff_X, ite_eq_left, sub_eq_zero] at zero one
  simp only [Nat.one_ne_zero, zero_ne_one, ↓reduceIte, sub_zero, zero_sub] at zero one
  exact ⟨zero,one⟩

end Tripod
