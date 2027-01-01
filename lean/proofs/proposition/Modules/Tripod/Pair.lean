import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Tripod

variable {S : Type*} [CommRing S]

theorem pairIdentity (x a c y l r : S)
    (left : (1 - a) * l = 2 - (1 + a) * c)
    (right : (1 + x * a) * r = 2 - c)
    (inv : (1 - a) * y = 1) :
    -l + x * r = (1 - x) * (c - 2) + 2 * a * (c - 1) * y - x ^ 2 * a * r := by
  linear_combination -y * left + l * inv + x * right +
    (c - 2) * inv

theorem pairTelescoping (x a c y l r p t : S)
    (left : (1 - a) * l = 2 - (1 + a) * c)
    (right : (1 + x * a) * r = 2 - c)
    (inv : (1 - a) * y = 1)
    (prev : p = (1 - t) * (1 + a) * c)
    (shift : a = x * t) :
    (1 + x) * t * (-l + x * r) =
      t * (c - 2) - x ^ 2 * t * (c - 2) +
        t ^ 2 * (2 * x * (1 + x) * (c - 1) * y - x ^ 3 * (1 + x) * r) ∧
    t * (c - 2) = t * (p - 2) + t ^ 2 * ((1 - x + a) * c) := by
  constructor
  · rw [pairIdentity x a c y l r left right inv, shift]
    ring
  · rw [prev, shift]
    ring

def block (x a c y r : S) : S :=
  (1 - x + a) * c + 2 * x * (1 + x) * (c - 1) * y - x ^ 3 * (1 + x) * r

theorem blockSplit (x a c y r w z : S)
    (right : (1 + x * a) * r = 2 - c)
    (inv : (1 - a) * y = 1)
    (oddInv : (1 - a * (x^2 * a)) * z = 1)
    (factor : c = (1+x) * (1+w)) :
    block x a c y r =
      1 - x ^ 4 + a * c + (1+x) * (1+x^2) * w +
      x * ((1 - x^2 * a) * (c-1) * y) +
      x^2 * (1+x) * ((c-1) * y - x^2 * a * ((c-1+x*a) * z)) +
      a * x * (1+x) * (c-1) * y + x^4 * (c-1) + x^3 * (1+x) * ((c-1+x*a) * z - (c-1)) := by
  unfold block
  have h : r = 1 - (1 - x*a) * (c - 1 + x*a) * z := by
    linear_combination (1 - x*a) * z * right + (1 - r) * oddInv
  rw [h]
  linear_combination (1 + x^2) * factor +
    (x + x^2 - x^3) * (c - 1) * inv

theorem residualSplit (x a c y z : S)
    (inv : (1 - a) * y = 1)
    (oddInv : (1 - a * (x^2 * a)) * z = 1) :
    (c-1) * y - x^2 * a * ((c-1+x*a) * z) =
      ((c-1 - x^2 * a * (c-1+x*a)) + a * ((1-x^2*a) * (c-1) * y)) * z := by
  linear_combination (c-1) * z * inv - (c-1) * y * oddInv

def floorBlock (x : S) : S :=
  1 + x^2 + 2*x^3 + x^4 + x^5 + x^6

theorem blockCertificate (x a c y r w z e p t u v : S)
    (right : (1 + x * a) * r = 2 - c)
    (inv : (1 - a) * y = 1)
    (oddInv : (1 - a * (x^2 * a)) * z = 1)
    (factor : c = (1+x) * (1+w))
    (low : a*c + (1+x)*(1+x^2)*w = e + x^3 + x^4 + x^6 + p)
    (mid : (1-x^2*a) * (c-1) * y = x + x^3 + t)
    (tail : (c-1)*y - x^2*a*((c-1+x*a)*z) = x + u)
    (first : c-1 = x + v) :
    block x a c y r = floorBlock x + e +
      (x^4 + p + x*t + x^2*(1+x)*u + a*x*(1+x)*(c-1)*y + x^4*v +
        x^3*(1+x)*((c-1+x*a)*z - (c-1))) := by
  rw [blockSplit x a c y r w z right inv oddInv factor]
  unfold floorBlock
  linear_combination low + x * mid + x^2 * (1+x) * tail + x^4 * first

theorem sumFloor (x : S) (n : ℕ) :
    (1 - x^4) * ((1-x+x^4) + ∑ i ∈ Finset.range n, x^(4*i+2) * floorBlock x) =
      (1 - x^4) * (1-x+x^4) + x^2 * (1 - x^(4*n)) * floorBlock x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add (1-x^4) (_ + _), ih,
      Nat.mul_succ, pow_add x (4*n) 4, pow_add x (4*n) 2]
    ring

theorem pairedSum (x : S) (d y : ℕ → S)
    (initial : d 0 = 1)
    (next : ∀ i, (1 + (-x) ^ (i+1)) * d (i+1) = d i)
    (inv : ∀ i, (1 - (-x) ^ (i+1)) * y i = 1)
    (n : ℕ) :
    (1+x) * (∑ i ∈ Finset.range (2*n+1), (-x)^i * (2-d i) * y i) =
      1 - x + (∑ i ∈ Finset.range n, (x^(2*i+1)) ^ 2 *
        block x (x^(2*i+2)) (d (2*i+2)) (y (2*i+1)) ((2-d (2*i+2)) * y (2*i+2))) +
      x^(2*n+1) * (2-d (2*n)) := by
  induction n with
  | zero =>
    have h := inv 0
    simp only [Nat.zero_add, pow_one, sub_neg_eq_add] at h
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one, Finset.sum_range_zero,
      pow_zero, pow_one, initial]
    linear_combination h
  | succ n ih =>
    have even : (-x)^(2*n+2) = x^(2*n+2) := by
      rw [show 2*n+2=2*(n+1) by omega, pow_mul, pow_mul, neg_sq]
    have odd : (-x)^(2*n+1) = -x^(2*n+1) := by
      rw [pow_succ, pow_succ x, pow_mul, pow_mul, neg_sq, mul_neg]
    have odd' : (-x)^(2*n+2+1) = -(x * x^(2*n+2)) := by
      rw [pow_succ, even, mul_neg, mul_comm]
    have h₁ := next (2*n)
    have h₂ := next (2*n+1)
    have h₃ := inv (2*n+1)
    have h₄ := inv (2*n+2)
    rw [odd, ← sub_eq_add_neg] at h₁
    rw [even] at h₂ h₃
    rw [odd', sub_neg_eq_add] at h₄
    have left : (1 - x^(2*n+2)) * ((2-d (2*n+1)) * y (2*n+1)) =
        2 - (1+x^(2*n+2)) * d (2*n+2) := by
      rw [h₂, mul_left_comm, h₃, mul_one]
    have right : (1 + x * x^(2*n+2)) * ((2-d (2*n+2)) * y (2*n+2)) = 2-d (2*n+2) := by
      rw [mul_left_comm, h₄, mul_one]
    have prev : d (2*n) = (1-x^(2*n+1)) * (1+x^(2*n+2)) * d (2*n+2) := by
      rw [mul_assoc, h₂, h₁]
    have shift : x^(2*n+2) = x * x^(2*n+1) := by rw [pow_succ']
    obtain ⟨h, h'⟩ := pairTelescoping _ _ _ _ _ _ _ _ left right h₃ prev shift
    rw [Nat.mul_succ, Finset.sum_range_succ _ (2*n+2), Finset.sum_range_succ _ (2*n+1),
      Finset.sum_range_succ _ n, odd, even, show 2*n+2+1=2+(2*n+1) by omega,
      pow_add x 2 (2*n+1)]
    unfold block at ih ⊢
    rw [shift] at h' ⊢
    linear_combination ih + h + h'

theorem residualRearrange (x a b c y z : S) (h : b=x^2*a) :
    (c-1-b*(c-1+x*a)+a*((1-b)*(c-1)*y))*z-x =
    ((1-b)*c-(1+x)+b+a*((1-b)*(c-1)*y-x^3*a))*z + x*(z-1) := by
  rw [h]
  ring

end Tripod
