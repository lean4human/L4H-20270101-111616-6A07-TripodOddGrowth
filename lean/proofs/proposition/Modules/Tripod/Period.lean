import Tripod.GrowthFloor

namespace Tripod
open PowerSeries

noncomputable def polySeries : List ℤ → PowerSeries ℤ
  | [] => 0
  | a :: p => C a + X * polySeries p

theorem coeff_polySeries (p : List ℤ) (n : ℕ) :
    coeff n (polySeries p) = p[n]?.getD 0 := by
  induction p generalizing n with
  | nil => simp [polySeries]
  | cons a p ih =>
    cases n with
    | zero => simp [polySeries, coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [polySeries, map_add, coeff_C, ← pow_one (X : PowerSeries ℤ),
        coeff_X_pow_mul, ih]
      simp

def periodicLoop (p : List ℤ) (step : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f+1, n => p[n]?.getD 0 +
      if 0 < step ∧ step ≤ n then periodicLoop p step f (n-step) else 0

def periodicCoeff (p : List ℤ) (step n : ℕ) : ℤ :=
  periodicLoop p step (n+1) n

theorem periodicLoop_stable (p : List ℤ) (step n u v : ℕ) (hu : n < u) (hv : n < v) :
    periodicLoop p step u n = periodicLoop p step v n := by
  induction u generalizing n v with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      simp only [periodicLoop]
      split
      next h => rw [ih (n-step) v (by omega) (by omega)]
      next => rfl

theorem periodic_step (p : List ℤ) (step n : ℕ) :
    periodicCoeff p step n =
      p[n]?.getD 0 + if 0 < step ∧ step ≤ n then periodicCoeff p step (n-step) else 0 := by
  unfold periodicCoeff
  rw [periodicLoop]
  split
  next h => rw [periodicLoop_stable p step (n-step) n (n-step+1) (by omega) (by omega)]
  next => rfl

theorem periodic_read (p : List ℤ) (step : ℕ) (hs : 0 < step) (n : ℕ) :
    coeff n (polySeries p * positiveDen step) = periodicCoeff p step n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : polySeries p * positiveDen step =
        polySeries p + (polySeries p * positiveDen step) * X^step := by
      conv_lhs => rw [denExpand step hs]
      ring
    rw [periodic_step, he, map_add, coeff_polySeries, coeff_mul_X_pow']
    by_cases hn : step ≤ n
    · rw [ite_eq_left hn, ite_eq_left ⟨hs,hn⟩, ih _ (by omega)]
    · rw [ite_eq_right hn, ite_eq_right fun h => hn h.2]

theorem periodic_nonnegative (p : List ℤ) (step : ℕ) (hs : 0 < step)
    (h : ∀ n : Fin (p.length + step), 0 ≤ periodicCoeff p step n) :
    PositivePart (polySeries p * positiveDen step) := by
  intro n
  rw [periodic_read _ _ hs]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p.length + step
    · exact h ⟨n, hn⟩
    · rw [periodic_step, List.getElem?_eq_none (by omega), Option.getD_none,
        ite_eq_left ⟨hs, by omega⟩, zero_add]
      exact ih _ (by omega)

theorem lift_periodic (f : PowerSeries ℤ) (steps : List ℕ) (p : List ℤ) (step : ℕ)
    (hp : ∀ j ∈ steps, 0 < j) (hs : 0 < step)
    (he : f * (steps.map (fun j => 1-X^j)).prod * (1-X^step) = polySeries p)
    (h : ∀ n : Fin (p.length + step), 0 ≤ periodicCoeff p step n) :
    PositivePart f := by
  have e : f * (steps.map (fun j => 1-X^j)).prod =
      polySeries p * positiveDen step := by
    rw [← he, mul_assoc, denCancel _ hs, mul_one]
  have hf : PositivePart (f * (steps.map (fun j => 1-X^j)).prod) :=
    e ▸ periodic_nonnegative _ _ hs h
  clear e h he hs p step
  induction steps with
  | nil => simpa using hf
  | cons j steps ih =>
    have hj : 0 < j := hp j (by simp)
    have e : f * (steps.map (fun j => 1-X^j)).prod =
        (f * ((j :: steps).map (fun j => 1-X^j)).prod) * positiveDen j := by
      simp only [List.map_cons, List.prod_cons]
      rw [mul_comm (1-X^j), ← mul_assoc, mul_assoc _ (1-X^j), denCancel _ hj, mul_one]
    exact ih (fun i hi => hp i (List.mem_cons_of_mem j hi)) (e ▸ positiveMul hf (denPositive _ hj))

end Tripod
