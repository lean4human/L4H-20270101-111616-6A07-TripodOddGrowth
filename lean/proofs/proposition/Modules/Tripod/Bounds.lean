import Tripod.Bridge
import Tripod.Pair

namespace Tripod

open PowerSeries

theorem denExpand (n : ℕ) (hn : 0 < n) :
    positiveDen n = 1 + X^n * positiveDen n := by
  have h := denCancel n hn
  linear_combination h

theorem denExtra (n : ℕ) (hn : 0 < n) : PositivePart (positiveDen n - 1) := by
  nth_rw 1 [denExpand n hn]
  rw [add_sub_cancel_left]
  exact positiveMul (positivePower n) (denPositive n hn)

theorem positiveOne : PositivePart (1 : PowerSeries ℤ) := by
  simpa using positivePower 0

theorem positiveZero : PositivePart (0 : PowerSeries ℤ) := by
  unfold PositivePart
  simp

theorem positiveX : PositivePart (X : PowerSeries ℤ) := by
  simpa using positivePower 1

theorem multiplyExtras {f g : PowerSeries ℤ}
    (hf : PositivePart (f-1)) (hg : PositivePart (g-1)) :
    PositivePart (f*g-1) := by
  rw [show f*g-1 = (f-1)*(g-1)+(f-1)+(g-1) by ring]
  exact positiveAdd (positiveAdd (positiveMul hf hg) hf) hg

theorem prodExtra (f : ℕ → PowerSeries ℤ) (n : ℕ)
    (h : ∀ i < n, PositivePart (f i - 1)) :
    PositivePart ((∏ i ∈ Finset.range n, f i) - 1) := by
  induction n with
  | zero => simpa using positiveZero
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact multiplyExtras (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem positiveExtra {f : PowerSeries ℤ} (h : PositivePart (f-1)) : PositivePart f := by
  simpa using positiveAdd positiveOne h

noncomputable def oddRest (n : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range n, (1 + X^(2*i+3))

noncomputable def denRest (n : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range n, positiveDen (2*(n+i+3))

noncomputable def stripped (n : ℕ) : PowerSeries ℤ := (1+X) * oddRest n * denRest n

noncomputable def shaped (n : ℕ) : PowerSeries ℤ :=
  stripped n * positiveDen (2*n+4)

theorem oddRestExtra (n : ℕ) : PositivePart (oddRest n - 1) := by
  apply prodExtra
  intro i _
  rw [add_sub_cancel_left]
  exact positivePower _

theorem denRestExtra (n : ℕ) : PositivePart (denRest n - 1) :=
  prodExtra _ n (fun _ _ => denExtra _ (by omega))

theorem strippedLower (n : ℕ) : PositivePart (stripped n - (1+X)) := by
  unfold stripped
  rw [mul_assoc, ← mul_sub_one]
  exact positiveMul (positiveAdd positiveOne positiveX)
    (multiplyExtras (oddRestExtra n) (denRestExtra n))

theorem restShape (n : ℕ) : shaped n * evenTail X (n+1) = oddFactorsThrough X (n+1) := by
  unfold evenTail oddFactorsThrough shaped stripped denRest oddRest
  rw [Finset.prod_range_succ', Finset.prod_range_succ']
  simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add, pow_one]
  have hc := denCancel (2*n+4) (by omega)
  have h : (∏ i ∈ Finset.range n, positiveDen (2*(n+i+3))) *
      (∏ i ∈ Finset.range n, (1-X^(2*(n+1+(i+1)+1)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [show n+1+(i+1)+1=n+i+3 by omega, mul_comm, denCancel _ (by omega)]
  rw [show 2*(n+1+1)=2*n+4 by omega]
  simp only [show ∀ i, 2*(i+1)+1=2*i+3 by intro i; omega]
  linear_combination
    ((1+X) * ∏ i ∈ Finset.range n, (1+X^(2*i+3))) *
    ((∏ i ∈ Finset.range n, positiveDen (2*(n+i+3))) *
     (∏ i ∈ Finset.range n, (1-X^(2*(n+1+(i+1)+1)))) * hc) +
    ((1+X) * ∏ i ∈ Finset.range n, (1+X^(2*i+3))) * h

theorem seriesShape (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1) (n : ℕ) :
    segment g 0 (2*(n+1)) = shaped n := by
  have h := evenDecomposition X (segment g 0) (by simp [segment]) (segmentStep g unit)
    (fun i => ⟨positiveDen (i+1), denCancel _ (by omega)⟩) (n+1)
  rw [← restShape n] at h
  have cancel : IsUnit (evenTail (X : PowerSeries ℤ) (n+1)) := by
    rw [isUnit_iff_constantCoeff]
    simp [evenTail, map_prod]
  obtain ⟨v,hv⟩ := cancel.exists_right_inv
  linear_combination v * h + (shaped n - segment g 0 (2*(n+1))) * hv

theorem oddRestLow (n : ℕ) (hn : 0 < n) :
    PositivePart (oddRest n - 1 - X^3) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold oddRest
  rw [Finset.prod_range_succ', Nat.mul_zero, Nat.zero_add, mul_comm, sub_sub]
  rw [← mul_sub_one]
  apply positiveMul (positiveAdd positiveOne (positivePower 3))
  apply prodExtra
  intro i _
  rw [add_sub_cancel_left]
  exact positivePower _

theorem strippedForm (n : ℕ) :
    (1-X^(2*n+4)) * shaped n = stripped n := by
  unfold shaped
  rw [mul_left_comm, denCancel _ (by omega), mul_one]

theorem weightExpand (n : ℕ) :
    shaped n = (1 + X) * (1 + (oddRest n * denRest n * positiveDen (2*n+4) - 1)) := by
  unfold shaped stripped
  ring

theorem weightExtra (n : ℕ) :
    PositivePart (oddRest n * denRest n * positiveDen (2*n+4) - 1) :=
  multiplyExtras (multiplyExtras (oddRestExtra n) (denRestExtra n)) (denExtra _ (by omega))

theorem shapeStart (n : ℕ) : PositivePart (shaped n - 1 - X) := by
  rw [weightExpand, show ∀ w : PowerSeries ℤ, (1+X)*(1+w) - 1 - X = (1+X)*w by
    intros; ring]
  exact positiveMul (positiveAdd positiveOne positiveX) (weightExtra n)

theorem shapeExtra (n : ℕ) : PositivePart (shaped n - 1) := by
  simpa using positiveAdd (shapeStart n) positiveX

theorem midPositive (n : ℕ) :
    PositivePart ((1-X^(2*n+4)) * (shaped n - 1) * positiveDen (2*n+2) - (X + X^3)) := by
  rw [mul_sub, strippedForm, mul_one, show ∀ v a : PowerSeries ℤ,
    v-(1-a) = (v-(1+X))+a+X by intros; ring]
  have h : PositivePart (stripped n - (1+X) + X^(2*n+4)) :=
    positiveAdd (strippedLower n) (positivePower _)
  cases n with
  | zero =>
    rw [show 2*0+2 = 2 by decide, add_mul, add_sub_assoc]
    apply positiveAdd (positiveMul h (denPositive _ (by omega)))
    rw [denExpand 2 (by omega)]
    rw [show ∀ f : PowerSeries ℤ, X*(1+X^2*f)-(X+X^3) = X^3*(f-1) by intros; ring]
    exact positiveMul (positivePower _) (denExtra _ (by omega))
  | succ n =>
    have ha := oddRestLow (n+1) (by omega)
    have hb := denRestExtra (n+1)
    have hh : PositivePart (stripped (n+1) - (1+X) - X^3) := by
      unfold stripped
      rw [show ∀ a b : PowerSeries ℤ, (1+X)*a*b-(1+X)-X^3 =
        (1+X)*a*(b-1)+(1+X)*(a-1-X^3)+X^4 by intros; ring]
      exact positiveAdd (positiveAdd
        (positiveMul (positiveMul (positiveAdd positiveOne positiveX)
          (positiveExtra (oddRestExtra _))) hb)
        (positiveMul (positiveAdd positiveOne positiveX) ha)) (positivePower _)
    rw [show ∀ a b y : PowerSeries ℤ, (a+b+X)*y-(X+X^3) =
      (a+b+X)*(y-1)+(a-X^3+b) by intros; ring]
    exact positiveAdd (positiveMul (positiveAdd h positiveX) (denExtra _ (by omega)))
      (positiveAdd hh (positivePower _))

noncomputable def gain (n : ℕ) : PowerSeries ℤ :=
  if n = 0 then X^2 else 0

noncomputable def extra (n : ℕ) : PowerSeries ℤ :=
  oddRest n * denRest n * positiveDen (2*n+4) - 1

theorem lowPositive (n : ℕ) : PositivePart
    (X^(2*n+2) * shaped n + (1+X)*(1+X^2)*extra n - (gain n + X^3 + X^4 + X^6)) := by
  have hp := positiveAdd positiveOne positiveX
  have hq := positiveAdd positiveOne (positivePower 2)
  by_cases h : n = 0
  · subst n
    have he : extra 0 = X^4 * positiveDen 4 := by
      simp only [extra, oddRest, denRest, Finset.prod_range_zero, one_mul, Nat.mul_zero,
        Nat.zero_add]
      linear_combination denExpand 4 (by omega)
    rw [he, gain, ite_eq_left rfl, Nat.mul_zero, Nat.zero_add]
    rw [show ∀ c y : PowerSeries ℤ,
      X^2*c+(1+X)*(1+X^2)*(X^4*y)-(X^2+X^3+X^4+X^6) =
      X^2*(c-1-X) + (1+X^2)*X^4*(y-1) + X^5*(1+X^2)*y by intros; ring]
    exact positiveAdd (positiveAdd (positiveMul (positivePower _) (shapeStart 0))
      (positiveMul (positiveMul hq (positivePower _)) (denExtra _ (by omega))))
      (positiveMul (positiveMul (positivePower _) hq) (denPositive _ (by omega)))
  · have hw : PositivePart (extra n-X^3) := by
      unfold extra
      rw [mul_assoc, show ∀ a b : PowerSeries ℤ, a*b-1-X^3=a*(b-1)+(a-1-X^3) by
        intros; ring]
      exact positiveAdd (positiveMul (positiveExtra (oddRestExtra n))
        (multiplyExtras (denRestExtra n) (denExtra _ (by omega)))) (oddRestLow n (by omega))
    rw [gain, ite_eq_right h, zero_add, show ∀ a b : PowerSeries ℤ,
      a+(1+X)*(1+X^2)*b-(X^3+X^4+X^6) = a+(1+X)*(1+X^2)*(b-X^3)+X^5 by
      intros; ring]
    exact positiveAdd (positiveAdd (positiveMul (positivePower _) (positiveExtra (shapeExtra n)))
      (positiveMul (positiveMul hp hq) hw)) (positivePower _)

theorem middleReserve (n : ℕ) : PositivePart
    ((1-X^(2*n+4)) * (shaped n-1) * positiveDen (2*n+2) - X^3 * X^(2*n+2)) := by
  have h := midPositive n
  rw [show ∀ t a : PowerSeries ℤ, t-X^3*a = (t-(X+X^3))+(X+X^3-X^3*a) by intros; ring]
  by_cases hn : n = 0
  · subst n
    have h' : PositivePart (stripped 0 - (1+X)) := strippedLower 0
    rw [mul_sub, strippedForm, mul_one, Nat.mul_zero, Nat.zero_add, Nat.zero_add]
    have he : positiveDen 2 = 1 + X^2 + X^4 * positiveDen 2 := by
      linear_combination (1+X^2) * denCancel 2 (by omega)
    rw [show ∀ c y : PowerSeries ℤ, ((c-(1-X^4))*y-(X+X^3))+(X+X^3-X^3*X^2) =
        (c-(1+X))*y+(X*y-X^5)+X^4*y by intros; ring]
    have p : PositivePart (X * positiveDen 2 - X^5) := by
      rw [show X*positiveDen 2-X^5 = X+X^3+X^5*(positiveDen 2-1) by linear_combination X*he]
      exact positiveAdd (positiveAdd positiveX (positivePower _))
        (positiveMul (positivePower _) (denExtra _ (by omega)))
    exact positiveAdd (positiveAdd (positiveMul h' (denPositive _ (by omega))) p)
      (positiveMul (positivePower _) (denPositive _ (by omega)))
  have ht : PositivePart (stripped n - (1+X) - X^3) := by
    unfold stripped
    rw [show ∀ a b : PowerSeries ℤ, (1+X)*a*b-(1+X)-X^3 =
      (1+X)*a*(b-1)+(1+X)*(a-1-X^3)+X^4 by intros; ring]
    exact positiveAdd (positiveAdd
      (positiveMul (positiveMul (positiveAdd positiveOne positiveX)
        (positiveExtra (oddRestExtra _))) (denRestExtra _))
      (positiveMul (positiveAdd positiveOne positiveX) (oddRestLow n (by omega)))) (positivePower _)
  rw [mul_sub, strippedForm, mul_one, show ∀ c b y a : PowerSeries ℤ,
    (c-(1-b))*y-(X+X^3)+(X+X^3-X^3*a) = ((c-(1+X)-X^3)+b+X)*y +
    X^3*(y-a) by intros; ring]
  apply positiveAdd
  · exact positiveMul (positiveAdd (positiveAdd ht (positivePower _)) positiveX)
      (denPositive _ (by omega))
  rw [show ∀ y a : PowerSeries ℤ, y-a=(1-a)*y+a*(y-1) by intros; ring, denCancel _ (by omega)]
  exact positiveMul (positivePower _) (positiveAdd positiveOne
    (positiveMul (positivePower _) (denExtra _ (by omega))))

theorem residualPositive (n : ℕ) : PositivePart
    ((shaped n - 1) * positiveDen (2*n+2) - X^2 * X^(2*n+2) *
      ((shaped n - 1 + X*X^(2*n+2)) * positiveDen (4*n+6)) - X) := by
  have he : X^2 * (X : PowerSeries ℤ)^(2*n+2) = X^(2*n+4) := by
    rw [← pow_add, show 2+(2*n+2)=2*n+4 by omega]
  have ho : (1 - X^(2*n+2) * (X^2 * X^(2*n+2))) * positiveDen (4*n+6) = 1 := by
    rw [he, ← pow_add, show 2*n+2+(2*n+4)=4*n+6 by omega, denCancel _ (by omega)]
  have e := residualSplit X (X^(2*n+2)) (shaped n) (positiveDen (2*n+2))
    (positiveDen (4*n+6)) (denCancel _ (by omega)) ho
  rw [he] at e
  rw [he, e]
  have h : PositivePart (stripped n - (1+X) + X^(2*n+4) +
      X^(2*n+2) * ((1-X^(2*n+4)) * (shaped n-1) * positiveDen (2*n+2) -
        X^3 * X^(2*n+2))) :=
    positiveAdd (positiveAdd (strippedLower _) (positivePower _))
      (positiveMul (positivePower _) (middleReserve n))
  rw [← strippedForm] at h
  rw [residualRearrange X _ _ _ _ _ he.symm]
  exact positiveAdd (positiveMul h (denPositive _ (by omega)))
    (positiveMul positiveX (denExtra _ (by omega)))

theorem blockLower (n : ℕ) (r : PowerSeries ℤ)
    (hr : (1 + X*X^(2*n+2)) * r = 2 - shaped n) : PositivePart
    (block X (X^(2*n+2)) (shaped n) (positiveDen (2*n+2)) r -
      (floorBlock X + gain n)) := by
  let a := (X : PowerSeries ℤ)^(2*n+2)
  let c := shaped n
  let y := positiveDen (2*n+2)
  let z := positiveDen (4*n+6)
  have he : X^2 * a = X^(2*n+4) := by
    unfold a
    rw [← pow_add, show 2+(2*n+2)=2*n+4 by omega]
  have ho : (1 - a * (X^2 * a)) * z = 1 := by
    rw [he]
    unfold a z
    rw [← pow_add, show 2*n+2+(2*n+4)=4*n+6 by omega, denCancel _ (by omega)]
  let p := a*c + (1+X)*(1+X^2)*extra n - (gain n+X^3+X^4+X^6)
  let t := (1-X^2*a)*(c-1)*y - (X+X^3)
  let u := (c-1)*y-X^2*a*((c-1+X*a)*z)-X
  let v := c-1-X
  have hc := blockCertificate X a c y r (extra n) z (gain n) p t u v hr
    (denCancel _ (by omega)) ho (weightExpand n)
    (by unfold p; ring) (by unfold t; ring) (by unfold u; ring) (by unfold v; ring)
  have ht : PositivePart t := by unfold t; rw [he]; exact midPositive n
  have hd := positiveAdd positiveOne positiveX
  have ha : PositivePart a := positivePower _
  have hb : PositivePart (c-1) := shapeExtra n
  have hz : PositivePart ((c-1+X*a)*z-(c-1)) := by
    rw [add_mul, add_sub_right_comm, ← mul_sub_one]
    exact positiveAdd (positiveMul hb (denExtra _ (by omega)))
      (positiveMul (positiveMul positiveX ha) (denPositive _ (by omega)))
  change PositivePart (block X a c y r - (floorBlock X + gain n))
  rw [hc, add_sub_cancel_left]
  apply positiveAdd _ (positiveMul (positiveMul (positivePower _) hd) hz)
  apply positiveAdd _ (positiveMul (positivePower _) (shapeStart n))
  apply positiveAdd _ (positiveMul (positiveMul (positiveMul (positiveMul ha positiveX)
    hd) hb) (denPositive _ (by omega)))
  exact positiveAdd (positiveAdd (positiveAdd (positivePower _) (lowPositive n))
    (positiveMul positiveX ht))
    (positiveMul (positiveMul (positivePower _) hd) (residualPositive n))

theorem sideEven (n : ℕ) : sideInv (2*n+1) = positiveDen (2*n+2) := by
  have h := sideCancel (2*n+1)
  rw [show 2*n+1+1 = 2*(n+1) by omega, pow_mul, neg_sq, ← pow_mul] at h
  rw [show 2*(n+1) = 2*n+2 by omega] at h
  linear_combination positiveDen (2*n+2) * h - sideInv (2*n+1) * denCancel (2*n+2) (by omega)

theorem sideOdd (n : ℕ) :
    (1 + X*X^(2*n+2)) * sideInv (2*n+2) = 1 := by
  have h := sideCancel (2*n+2)
  rw [pow_succ', show 2*n+2=2*(n+1) by omega, pow_mul, neg_sq, ← pow_mul, neg_mul,
    sub_neg_eq_add] at h
  rw [show 2*(n+1)=2*n+2 by omega] at h
  exact h

theorem blockForSum (g : ℕ → PowerSeries ℤ)
    (unit : ∀ i : ℕ, (1 + (-X)^(i+1)) * g (i+1) = 1) (i : ℕ) :
    PositivePart (block X (X^(2*i+2)) (segment g 0 (2*i+2)) (sideInv (2*i+1))
      ((2 - segment g 0 (2*i+2)) * sideInv (2*i+2)) - (floorBlock X + gain i)) := by
  rw [sideEven, show 2*i+2=2*(i+1) by omega, seriesShape g unit i,
    show 2*(i+1)=2*i+2 by omega]
  apply blockLower
  rw [mul_left_comm, sideOdd, mul_one]

end Tripod
