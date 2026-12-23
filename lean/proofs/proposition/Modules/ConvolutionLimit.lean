import ConvolutionBounds

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TailResidual

theorem self_fiber_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal / (tail μ t).toReal)
      atTop (𝓝 2)) :
    Tendsto (fun t : ℝ => (fiberTail μ μ t).toReal/(tail μ t).toReal) atTop (𝓝 1) := by
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he (t : ℝ) : ((μ.prod μ) (exceed t)).toReal / (tail μ t).toReal - 1 =
      (fiberTail μ μ t).toReal / (tail μ t).toReal := by
    have hm : fiberTail μ μ t ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _)
      (fiberTail_le_measure μ μ _ t)
    rw [exceed_cross μ μ hpos,ENNReal.toReal_add (measure_ne_top _ _) hm]
    change ((tail μ t).toReal + (fiberTail μ μ t).toReal)/(tail μ t).toReal-1 = _
    have ht : (tail μ t).toReal ≠ 0 :=
      (ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)).ne'
    rw [add_div,div_self ht,add_sub_cancel_left]
  have hh := hs.sub hc
  simpa only [he,show (2:ℝ)-1=1 by norm_num] using hh

theorem cross_fiber_limit (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hpos : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal / (tail μ t).toReal)
      atTop (𝓝 2))
    {k : ℝ} (hk : 0 < k)
    (hn : Tendsto (fun t : ℝ => (tail ν t).toReal / (tail μ t).toReal) atTop (𝓝 k)) :
    Tendsto (fun t : ℝ => (fiberTail μ ν t).toReal / (tail μ t).toReal) atTop (𝓝 k) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let d := min (ε/2) (k/2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdk : d ≤ k/2 := min_le_right _ _
  have hde : d ≤ ε/2 := min_le_left _ _
  have hv := Metric.tendsto_nhds.1 hn d hd
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 hv
  let L := max 1 L₀
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hpoint (s : ℝ) (hs : L ≤ s) :
      k-d ≤ (tail ν s).toReal/(tail μ s).toReal ∧
      (tail ν s).toReal/(tail μ s).toReal ≤ k+d := by
    have h := hL₀ s ((le_max_right _ _).trans hs)
    rw [Real.dist_eq,abs_lt] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hmu (t : ℝ) : 0 < (tail μ t).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)
  have hlo (s : ℝ) (hs : L ≤ s) : (k-d)*(tail μ s).toReal ≤ (tail ν s).toReal :=
    (le_div_iff₀ (hmu s)).mp (hpoint s hs).1
  have hhi (s : ℝ) (hs : L ≤ s) : (tail ν s).toReal ≤ (k+d)*(tail μ s).toReal :=
    (div_le_iff₀ (hmu s)).mp (hpoint s hs).2
  have hself := self_fiber_limit μ hpos hunbounded hs
  have hI := interval_small μ hunbounded (residual_small μ hpos hunbounded hs) L hL
  have hupper := (hself.const_mul (k+d)).add hI
  have hlower := (hself.const_mul (k-d)).sub (hI.const_mul (k-d))
  have hupper' : ∀ᶠ t : ℝ in atTop,
      (k+d)*((fiberTail μ μ t).toReal/(tail μ t).toReal) +
      (μ (Ioc (t-L) t)).toReal/(tail μ t).toReal < k+ε := by
    refine hupper.eventually (Iio_mem_nhds ?_)
    linarith
  have hlower' : ∀ᶠ t : ℝ in atTop,
      k-ε < (k-d)*((fiberTail μ μ t).toReal/(tail μ t).toReal) -
      (k-d)*((μ (Ioc (t-L) t)).toReal/(tail μ t).toReal) := by
    refine hlower.eventually (Ioi_mem_nhds ?_)
    linarith
  filter_upwards [hupper',hlower'] with t hu hl
  rw [Real.dist_eq,abs_lt]
  have ht1 := fiber_bound μ ν t L (k+d) hL.le (by linarith) hhi
  have ht2 := fiber_lower μ ν t L (k-d) hL.le (by linarith) hlo
  have hb1 := (div_le_div_iff_of_pos_right (hmu t)).mpr ht1
  have hb2 := (div_le_div_iff_of_pos_right (hmu t)).mpr ht2
  rw [add_div, mul_div_assoc] at hb1
  rw [sub_div, mul_div_assoc, mul_div_assoc] at hb2
  constructor <;> linarith

end TailResidual

