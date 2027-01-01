import Mathlib.RingTheory.PowerSeries.Basic

namespace Tripod

open PowerSeries

theorem geometricCancel (k : ℕ) (hk : 0 < k) (g : PowerSeries ℤ)
    (hg : ∀ j, coeff j g = if k ∣ j then (-1 : ℤ) ^ (j / k) else 0) :
    (1 + X ^ k) * g = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_one]
  by_cases h : n < k
  · rw [mul_comm, coeff_mul_X_pow', ite_eq_right (by omega : ¬k ≤ n), add_zero, hg]
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right (fun hd => (Nat.le_of_dvd (by omega) hd).not_gt h), ite_eq_right hn]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [Nat.add_comm k d, coeff_X_pow_mul, hg, hg,

      ite_eq_right (by omega : d + k ≠ 0), Nat.add_div_right _ hk, pow_succ]
    simp only [Nat.dvd_add_self_right]
    split <;> simp

theorem vanishTail (g h : PowerSeries ℤ) (n : ℕ) (e : X ^ (n+1) ∣ g - h) :
    coeff n g = coeff n h := by
  obtain ⟨s, hs⟩ := e
  apply sub_eq_zero.mp
  rw [← map_sub, hs, mul_comm, coeff_mul_X_pow', ite_eq_right (by omega : ¬n+1 ≤ n)]

def PositivePart (f : PowerSeries ℤ) : Prop :=
  ∀ n, 0 ≤ coeff n f

theorem positiveAdd {f g : PowerSeries ℤ} (hf : PositivePart f) (hg : PositivePart g) :
    PositivePart (f+g) := by
  intro n
  rw [map_add]
  exact add_nonneg (hf n) (hg n)

theorem positiveMul {f g : PowerSeries ℤ} (hf : PositivePart f) (hg : PositivePart g) :
    PositivePart (f*g) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i.1) (hg i.2)

theorem positivePower (n : ℕ) : PositivePart (X ^ n) := by
  intro i
  rw [coeff_X_pow]
  split <;> decide

theorem positiveGeom (k : ℕ) (hk : 0 < k) (g : PowerSeries ℤ)
    (hg : (1-X^k) * g = 1) : PositivePart g := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he : g = 1 + g * X^k := by
      rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hg
      rw [mul_comm g]
      exact hg
    rw [he, map_add, coeff_one, coeff_mul_X_pow']
    apply add_nonneg
    · split <;> decide
    · split
      · exact ih _ (by omega)
      · exact le_rfl

theorem preserveSign (f : PowerSeries ℤ) (k n : ℕ) (hk : 3 ≤ k) (ho : k % 2 = 1)
    (prior : ∀ i, i ≤ n → 2 ≤ i → (if i = 3 then -1 else 0) < coeff i f)
    (handled : 3 < k → 3 ≤ n → 0 < coeff 3 f)
    (reserve : ∀ i, i ≤ n → k < i → i % 2 = 0 → 1 < coeff i f)
    (oneLoss : coeff 1 f = -1) (start : coeff 0 f = 1) :
    (∀ i, i ≤ n → 2 ≤ i → 0 < coeff i (f * (1 + X^k))) ∧
    (∀ i, i ≤ n → k+2 < i → i % 2 = 0 → 1 < coeff i (f * (1 + X^k))) := by
  constructor
  · intro i hi h₂
    rw [mul_add, mul_one, map_add, coeff_mul_X_pow']
    split
    · by_cases h : i = k
      · subst i
        rw [Nat.sub_self, start]
        have := prior k hi h₂
        split at this <;> omega
      by_cases h' : i = k + 1
      · subst i
        rw [show k+1-k=1 by omega, oneLoss]
        have := reserve (k+1) hi (by omega) (by omega)
        omega
      have ha := prior i hi h₂
      rw [ite_eq_right (by omega : i ≠ 3)] at ha
      have hb := prior (i-k) (by omega) (by omega)
      split at hb <;> omega
    · rw [add_zero]
      have ha := prior i hi h₂
      by_cases h₃ : i = 3
      · subst i
        exact handled (by omega) hi
      rwa [ite_eq_right h₃] at ha
  · intro i hi h₂ heven
    rw [mul_add, mul_one, map_add, coeff_mul_X_pow', ite_eq_left (by omega : k ≤ i)]
    have := reserve i hi (by omega) heven
    have hb := prior (i-k) (by omega) (by omega)
    split at hb <;> omega

theorem oddFactors (f : PowerSeries ℤ) (n : ℕ)
    (oneLoss : coeff 1 f = -1) (start : coeff 0 f = 1)
    (prior : ∀ i, i ≤ n → 2 ≤ i → (if i = 3 then -1 else 0) < coeff i f)
    (reserve : ∀ i, i ≤ n → 3 < i → i % 2 = 0 → 1 < coeff i f) (j : ℕ) :
    let g := f * ∏ i ∈ Finset.range j, (1 + X^(2*i+3))
    (∀ i, i ≤ n → 2 ≤ i → (if i = 3 then -1 else 0) < coeff i g) ∧
    (0 < j → ∀ i, i ≤ n → 2 ≤ i → 0 < coeff i g) ∧
    (∀ i, i ≤ n → 2*j+3 < i → i % 2 = 0 → 1 < coeff i g) ∧
    coeff 1 g = -1 ∧ coeff 0 g = 1 := by
  induction j with
  | zero => simp only [Finset.prod_range_zero, mul_one]
            exact ⟨prior, fun h => by omega, reserve, oneLoss, start⟩
  | succ j ih =>
    dsimp only at *
    obtain ⟨pos, handled, strong, loss, base⟩ := ih
    rw [Finset.prod_range_succ, ← mul_assoc]
    obtain ⟨a, b⟩ := preserveSign _ (2*j+3) n (by omega) (by omega) pos
      (fun h h₃ => handled (by omega) 3 h₃ (by omega)) strong loss base
    refine ⟨?_, fun _ => a, fun i hi h => b i hi (by omega), ?_, ?_⟩
    · intro i hi he
      have := a i hi he
      split <;> omega
    · rw [mul_add, mul_one, map_add, coeff_mul_X_pow',
        ite_eq_right (by omega : ¬2*j+3 ≤ 1), add_zero, loss]
    · rw [mul_add, mul_one, map_add, coeff_mul_X_pow',
        ite_eq_right (by omega : ¬2*j+3 ≤ 0), add_zero, base]

end Tripod
