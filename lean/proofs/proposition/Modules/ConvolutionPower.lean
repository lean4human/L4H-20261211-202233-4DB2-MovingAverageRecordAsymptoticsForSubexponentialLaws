import ConvolutionLimit

open MeasureTheory Set Filter
open scoped ENNReal Topology MeasureTheory

namespace TailResidual

theorem conv_tail (μ ν : Measure ℝ) (t : ℝ) :
    tail (μ ∗ ν) t = (μ.prod ν) (exceed t) := by
  unfold tail Measure.conv
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  rfl

theorem conv_positive (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Ioi 0) = 1) (hν : ν (Ioi 0) = 1) : (μ ∗ ν) (Ioi 0) = 1 := by
  have hl : (μ.prod ν) (Ioi 0 ×ˢ Ioi 0) ≤ tail (μ ∗ ν) 0 := by
    rw [conv_tail]
    apply measure_mono
    intro z hz
    have hh : 0 < z.1 ∧ 0 < z.2 := hz
    exact add_pos hh.1 hh.2
  rw [Measure.prod_prod,hμ,hν,one_mul] at hl
  exact le_antisymm prob_le_one hl

theorem cross_conv_limit (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Ioi 0) = 1) (hν : ν (Ioi 0) = 1)
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal/(tail μ t).toReal)
      atTop (𝓝 2))
    {k : ℝ} (hk : 0 < k)
    (hn : Tendsto (fun t : ℝ => (tail ν t).toReal/(tail μ t).toReal) atTop (𝓝 k)) :
    Tendsto (fun t : ℝ => (tail (μ ∗ ν) t).toReal/(tail μ t).toReal)
      atTop (𝓝 (k+1)) := by
  have h := (cross_fiber_limit μ ν hμ hunbounded hs hk hn).add
    (tendsto_const_nhds (x:=(1:ℝ)))
  have he (t : ℝ) :
      (tail (μ ∗ ν) t).toReal/(tail μ t).toReal =
        (fiberTail μ ν t).toReal/(tail μ t).toReal+1 := by
    have hf : fiberTail μ ν t ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _)
      (fiberTail_le_measure μ ν _ t)
    have ht : (tail μ t).toReal ≠ 0 :=
      (ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)).ne'
    rw [conv_tail,exceed_cross μ ν hν,ENNReal.toReal_add (measure_ne_top _ _) hf]
    change ((tail μ t).toReal+(fiberTail μ ν t).toReal)/(tail μ t).toReal = _
    rw [add_div,div_self ht,add_comm]
  simpa only [he] using h

noncomputable def positivePower (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => μ
  | k+1 => μ ∗ positivePower μ k

instance probability_power (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (positivePower μ k) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure μ)
  | succ k ih =>
    let := ih
    exact inferInstanceAs (IsProbabilityMeasure (μ ∗ positivePower μ k))

theorem positive_power (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Ioi 0) = 1)
    (k : ℕ) : (positivePower μ k) (Ioi 0) = 1 := by
  induction k with
  | zero => exact hμ
  | succ k ih => exact conv_positive μ (positivePower μ k) hμ ih

theorem positive_power_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal/(tail μ t).toReal)
      atTop (𝓝 2)) (k : ℕ) :
    Tendsto (fun t : ℝ => (tail (positivePower μ k) t).toReal/(tail μ t).toReal)
      atTop (𝓝 ((k:ℝ)+1)) := by
  induction k with
  | zero =>
    have he (t : ℝ) : (tail (positivePower μ 0) t).toReal/(tail μ t).toReal = 1 :=
      div_self (ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)).ne'
    simp only [he,Nat.cast_zero,zero_add]
    exact tendsto_const_nhds
  | succ k ih =>
    have h := cross_conv_limit μ (positivePower μ k) hμ (positive_power μ hμ k)
      hunbounded hs (show (0:ℝ)<(k:ℝ)+1 by positivity) ih
    simpa only [positivePower,Nat.cast_succ] using h

end TailResidual

