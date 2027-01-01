import Tripod.GrowthEnvelope
namespace Tripod
open PowerSeries
noncomputable section

theorem fourExtra (i : ℕ) :
    ∃ b : PowerSeries ℤ, PositivePart b ∧ shaped (i+3) = fourOdd*(1+b) := by
  let o : PowerSeries ℤ := ∏ j ∈ Finset.range i, (1+X^(2*(3+j)+3))
  have ho : PositivePart (o-1) := by
    apply prodExtra
    intro j _
    rw [add_sub_cancel_left]
    exact positivePower _
  let v := o * denRest (i+3) * positiveDen (2*(i+3)+4)
  have hv : PositivePart (v-1) := multiplyExtras (multiplyExtras ho (denRestExtra _))
    (denExtra _ (by omega))
  refine ⟨v-1,hv,?_⟩
  rw [add_sub_cancel, shaped, stripped, oddRest, Nat.add_comm i 3, Finset.prod_range_add _ 3 i, Nat.add_comm 3 i]
  unfold fourOdd v o
  simp only [Finset.prod_range_succ _ 2, Finset.prod_range_succ _ 1,
    Finset.prod_range_succ _ 0, Finset.prod_range_zero, one_mul]
  ring

theorem weight_split (w a c y r alt b : PowerSeries ℤ)
    (hc : c = fourOdd * (1+b)) (he : r = (2-c)*alt) :
    w * block X a c y r =
      kernel (envS w) (envY w 1) (envZ w 1) a y alt +
      b * kernel (envS w) (envY w 0) (envZ w 0) a y alt := by
  rw [he, hc]
  unfold block kernel envS envY envZ
  ring

theorem growth_large (w m : PowerSeries ℤ)
    (h : Envelope (envS w) (envY w 1) (envZ w 1) m)
    (h' : Envelope (envS w) (envY w 0) (envZ w 0) m) (i : ℕ) :
    PositivePart (w * growthJ (i+3)) := by
  obtain ⟨b,hb,hc⟩ := fourExtra i
  rw [growthJ, sideEven, show 2*(i+3)+2=2*(i+3+1) by omega, seriesShape _ growthFactorCancel,
    show 2*(i+3+1)=2*(i+3)+2 by omega, weight_split _ _ _ _ _ _ b hc rfl]
  exact positiveAdd (kernel_positive h _ (by omega) _ (sideOdd _))
    (positiveMul hb (kernel_positive h' _ (by omega) _ (sideOdd _)))

theorem vGrowth (i : ℕ) : PositivePart (growthV * growthJ (i+1)) := by
  match i with
  | 0 => exact secondV
  | 1 => exact thirdV
  | j+2 => exact growth_large _ _ envv1 envv0 j

theorem wGrowth (i : ℕ) : PositivePart (positiveDen 4 * growthJ (i+1)) := by
  match i with
  | 0 => exact secondW
  | 1 => exact thirdW
  | j+2 => exact growth_large _ _ envw1 envw0 j

theorem signedGrowth (n : ℕ) (hn : 3 ≤ n) :
    0 < (-1 : ℤ)^(n+2) *
        (tripodCoeff 1 1 1 (-1) (-1) (-1) (n+2) - tripodCoeff 1 1 1 (-1) (-1) (-1) n) :=
  difference_floor growth_reserve growth_base_bound vGrowth wGrowth n hn

end
end Tripod
