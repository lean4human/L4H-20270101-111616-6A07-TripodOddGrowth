import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Basic

namespace Tripod

variable {S : Type*} [CommRing S]

def row (q : S) (r : ℕ → ℕ → S) (m n : ℕ) : S :=
  (1 - q ^ (m + 1)) * ∑ i ∈ Finset.range n, q ^ i * r m i

theorem shiftRow (q : S) (r : ℕ → ℕ → S)
    (step : ∀ i j, (1 + q ^ (i + 1)) * r (i + 1) j = (1 + q ^ (i + 1) * q ^ j) * r i j)
    (side : ∀ i j, (1 + q ^ (j + 1)) * r i (j + 1) = (1 + q ^ (i + 1) * q ^ j) * r i j)
    (start : ∀ i, r i 0 = 1) (m n : ℕ) :
    (1 + q ^ (m + 1)) * row q r (m + 1) n =
      row q r m n + q ^ (m + 1) * (2 - q ^ n * ((1 + q ^ n) * r m n)) := by
  induction n with
  | zero => simp [row, start, one_add_one_eq_two]
  | succ n ih =>
    unfold row at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h := step m n
    have h' := side m n
    rw [pow_succ q (m+1), pow_succ q n]
    rw [pow_succ q n] at h'
    linear_combination ih + (1 - q ^ (m+1) * q) * q ^ n * h + q ^ (m+1) * q ^ n * q * h'

theorem rowRemainder (q : S) (r : ℕ → ℕ → S) (d : ℕ → S)
    (step : ∀ i j, (1 + q ^ (i + 1)) * r (i + 1) j = (1 + q ^ (i + 1) * q ^ j) * r i j)
    (side : ∀ i j, (1 + q ^ (j + 1)) * r i (j + 1) = (1 + q ^ (i + 1) * q ^ j) * r i j)
    (start : ∀ i, r i 0 = 1) (top : ∀ j, r 0 j = 1)
    (initial : d 0 = 1) (next : ∀ i, (1 + q ^ (i + 1)) * d (i + 1) = d i)
    (units : ∀ i : ℕ, ∃ u : S, u * (1 + q ^ (i + 1)) = 1)
    (m n : ℕ) : q ^ n ∣ row q r m n - (2 - d m) := by
  induction m with
  | zero =>
    refine ⟨-1, ?_⟩
    simp only [row, top, mul_one, initial, zero_add, pow_one]
    linear_combination -geom_sum_mul q n
  | succ m ih =>
    obtain ⟨u, hu⟩ := units m
    obtain ⟨z, hz⟩ := ih
    refine ⟨u * (z - q ^ (m+1) * ((1 + q ^ n) * r m n)), ?_⟩
    calc
      _ = u * ((1 + q ^ (m+1)) * (row q r (m+1) n - (2 - d (m+1)))) := by
        rw [← mul_assoc, hu, one_mul]
      _ = _ := by
        rw [mul_sub (1 + q ^ (m+1)), shiftRow q r step side start, mul_sub (1 + q ^ (m+1)), next]
        linear_combination u * hz

def sideProduct (q : S) (n : ℕ) : S :=
  ∏ i ∈ Finset.range n, (1 + q ^ (i+1))

def ratio (q : S) (d : ℕ → S) (m n : ℕ) : S :=
  sideProduct q (m+n) * d m * d n

theorem ratioStep (q : S) (d : ℕ → S)
    (next : ∀ i, (1 + q ^ (i + 1)) * d (i + 1) = d i) (i j : ℕ) :
    (1 + q ^ (i+1)) * ratio q d (i+1) j = (1 + q ^ (i+1) * q ^ j) * ratio q d i j := by
  unfold ratio sideProduct
  rw [show i+1+j = i+j+1 by omega, Finset.prod_range_succ,
    show i+j+1 = i+1+j by omega, pow_add q (i+1) j]
  linear_combination (∏ k ∈ Finset.range (i+j), (1 + q ^ (k+1))) *
    (1 + q ^ (i+1) * q ^ j) * d j * next i

theorem ratioSymm (q : S) (d : ℕ → S) (m n : ℕ) :
    ratio q d m n = ratio q d n m := by
  unfold ratio
  rw [Nat.add_comm]
  ring

theorem prefixCancel (q : S) (d : ℕ → S)
    (initial : d 0 = 1) (next : ∀ i, (1 + q ^ (i + 1)) * d (i + 1) = d i)
    (n : ℕ) : sideProduct q n * d n = 1 := by
  induction n with
  | zero => simp [sideProduct, initial]
  | succ n ih =>
    unfold sideProduct at *
    rw [Finset.prod_range_succ, mul_assoc, next, ih]

theorem collapse (q : S) (d : ℕ → S) (initial : d 0 = 1)
    (next : ∀ i, (1 + q ^ (i + 1)) * d (i + 1) = d i)
    (units : ∀ i : ℕ, ∃ u : S, u * (1 + q ^ (i + 1)) = 1)
    (m n : ℕ) : q ^ n ∣ row q (ratio q d) m n - (2 - d m) := by
  have h (i : ℕ) : ratio q d i 0 = 1 := by
    simp only [ratio, Nat.add_zero, initial, mul_one, prefixCancel q d initial next]
  apply rowRemainder q _ d (ratioStep q d next) _ h _ initial next units
  · intro i j
    rw [ratioSymm q d i (j+1), ratioSymm q d i j]
    rw [ratioStep q d next j i, pow_succ q i, pow_succ q j]
    ring
  · intro j
    rw [ratioSymm, h]

def segment (g : ℕ → S) (start len : ℕ) : S :=
  ∏ i ∈ Finset.range len, g (start+i+1)

theorem segmentJoin (g : ℕ → S) (m n : ℕ) :
    segment g 0 (m+n) = segment g 0 m * segment g m n := by
  simp only [segment, Nat.zero_add, Finset.prod_range_add]

theorem segmentSmall (q : S) (g : ℕ → S)
    (unit : ∀ i : ℕ, (1 + q ^ (i+1)) * g (i+1) = 1)
    (m n : ℕ) : q ^ m ∣ segment g m n - 1 := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    have h : q ^ m ∣ g (m+n+1) - 1 := by
      refine ⟨-(q ^ (n+1) * g (m+n+1)), ?_⟩
      have hu := unit (m+n)
      rw [Nat.add_assoc, pow_add] at hu
      linear_combination hu
    unfold segment at *
    rw [Finset.prod_range_succ, show ∀ a b : S, a*b-1 = (a-1)*b+(b-1) by
      intros; ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) h

theorem segmentBridge (q : S) (g : ℕ → S)
    (unit : ∀ i : ℕ, (1 + q ^ (i+1)) * g (i+1) = 1)
    (m n : ℕ) :
    q ^ n ∣ segment g m n - segment g 0 n * sideProduct q m := by
  have canc : sideProduct q m * segment g 0 m = 1 := by
    apply prefixCancel q (segment g 0) _ _ m
    · simp [segment]
    · intro i
      simp only [segment, Finset.prod_range_succ, Nat.zero_add]
      rw [mul_left_comm, unit, mul_one]
  have h := segmentSmall q g unit n m
  have e : segment g m n = segment g 0 n * segment g n m * sideProduct q m := by
    rw [← segmentJoin, Nat.add_comm, segmentJoin]
    linear_combination -segment g m n * canc
  rw [e, show ∀ a b c : S, a*b*c-a*c=a*(b-1)*c by intros; ring]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

def truncated (q : S) (g : ℕ → S) (n : ℕ) : S :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    q ^ (i+j) * segment g 0 i * segment g 0 j * segment g (i+j) n

theorem reduceDouble (q : S) (g : ℕ → S)
    (unit : ∀ i : ℕ, (1 + q ^ (i+1)) * g (i+1) = 1)
    (u : ℕ → S) (hu : ∀ i, (1 - q ^ (i+1)) * u i = 1)
    (n : ℕ) :
    q ^ n ∣ truncated q g n - segment g 0 n *
      ∑ i ∈ Finset.range n, q ^ i * (2 - segment g 0 i) *
        u i := by
  let d := segment g 0
  have next (i : ℕ) : (1 + q ^ (i+1)) * d (i+1) = d i := by
    simp only [d, segment, Finset.prod_range_succ, Nat.zero_add]
    rw [mul_left_comm, unit, mul_one]
  have units (i : ℕ) : ∃ u : S, u * (1 + q ^ (i+1)) = 1 :=
    ⟨g (i+1), by rw [mul_comm, unit]⟩
  unfold truncated
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have e := collapse q d (by simp [d, segment]) next units i n
  obtain ⟨s, hs⟩ := e
  have inner : q ^ n ∣
      (∑ j ∈ Finset.range n, q^(i+j) * d i * d j * segment g (i+j) n) -
      d n * q^i * (∑ j ∈ Finset.range n, q^j * ratio q d i j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    obtain ⟨v, hv⟩ := segmentBridge q g unit (i+j) n
    refine ⟨q^(i+j) * d i * d j * v, ?_⟩
    unfold ratio d
    rw [pow_add]
    linear_combination q^i * q^j * segment g 0 i * segment g 0 j * hv
  obtain ⟨v, hv⟩ := inner
  refine ⟨v + d n * q^i * u i * s, ?_⟩
  change _ - d n * (q^i * (2 - d i) * u i) = _
  unfold row at hs
  linear_combination hv + d n * q^i * u i * hs -
    d n * q^i * (∑ j ∈ Finset.range n, q^j * ratio q d i j) * hu i

end Tripod
