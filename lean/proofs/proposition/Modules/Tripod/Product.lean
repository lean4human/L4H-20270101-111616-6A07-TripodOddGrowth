import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Tripod

variable {S : Type*} [CommRing S]

def oddFactorsThrough (x : S) (n : ℕ) : S :=
  ∏ i ∈ Finset.range n, (1 + x^(2*i+1))

def evenTail (x : S) (n : ℕ) : S :=
  ∏ i ∈ Finset.range n, (1 - x^(2*(n+i+1)))

theorem shiftEven (x : S) (n : ℕ) :
    (1-x^(2*n+2)) * evenTail x (n+1) =
      evenTail x n * ((1-x^(2*(2*n+1))) * (1-x^(2*(2*n+2)))) := by
  unfold evenTail
  have h := Finset.prod_range_succ' (fun i => 1 - x^(2*(n+i+1))) n
  rw [Finset.prod_range_succ] at h
  simp only [Nat.add_zero, show n+n+1=2*n+1 by omega,
    show ∀ i, n+(i+1)+1 = n+1+i+1 by intro i; omega] at h
  rw [Finset.prod_range_succ _ n, show n+1+n+1 = 2*n+2 by omega,
    show 2*n+2 = 2*(n+1) by omega]
  linear_combination -(1 - x^(2*(2*(n+1)))) * h

theorem evenDecomposition (x : S) (d : ℕ → S)
    (initial : d 0 = 1) (next : ∀ i, (1 + (-x) ^ (i+1)) * d (i+1) = d i)
    (unit : ∀ i, ∃ v : S, (1 - x ^ (i+1)) * v = 1)
    (n : ℕ) : d (2*n) * evenTail x n = oddFactorsThrough x n := by
  induction n with
  | zero => simp [evenTail, oddFactorsThrough, initial]
  | succ n ih =>
    have h₁ := next (2*n)
    have h₂ := next (2*n+1)
    have even : (-x)^(2*n+2) = x^(2*n+2) := by
      rw [show 2*n+2=2*(n+1) by omega, pow_mul, pow_mul, neg_sq]
    have odd : (-x)^(2*n+1) = -x^(2*n+1) := by
      rw [pow_succ, pow_succ x, pow_mul, pow_mul, neg_sq, mul_neg]
    rw [odd, ← sub_eq_add_neg] at h₁
    rw [even] at h₂
    obtain ⟨v,hv⟩ := unit (2*n+1)
    have split : evenTail x (n+1) =
        evenTail x n * ((1-x^(2*n+1)) * (1+x^(2*n+1)) * (1+x^(2*n+2))) := by
      have he := shiftEven x n
      rw [pow_mul, pow_mul x 2 (2*n+2)] at he
      linear_combination v * he - (evenTail x (n+1) -
        evenTail x n * ((1-x^(2*n+1)) * (1+x^(2*n+1)) * (1+x^(2*n+2)))) * hv
    rw [Nat.mul_succ, split]
    unfold oddFactorsThrough at *
    rw [Finset.prod_range_succ, ← ih, ← h₁, ← h₂]
    ring

end Tripod
