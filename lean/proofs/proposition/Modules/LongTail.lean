import TailResidual

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TailResidual

theorem rectangle_le_residual (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {H t : ℝ} :
    (μ (Ioc (t-H) t)) * (μ (Ioc H t)) ≤ (μ.prod μ) (residual t) := by
  rw [← Measure.prod_prod]
  apply measure_mono
  intro z hz
  have h : (t-H < z.1 ∧ z.1 ≤ t) ∧ (H < z.2 ∧ z.2 ≤ t) := hz
  exact ⟨by linarith [h.1.1,h.2.1],h.1.2,h.2.2⟩

theorem interval_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    (μ (Ioc a b)).toReal = (tail μ a).toReal - (tail μ b).toReal := by
  have he : Ioc a b = Ioi a \ Ioi b := by ext x; simp
  rw [he,measure_sdiff (Ioi_subset_Ioi hab) measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (Ioi_subset_Ioi hab)) (measure_ne_top _ _)]
  rfl

theorem long_tail_shift (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hr : Tendsto (fun t : ℝ => ((μ.prod μ) (residual t)).toReal / (tail μ t).toReal)
      atTop (𝓝 0))
    (H : ℝ) (hH : 0 < H) :
    Tendsto (fun t : ℝ => (tail μ (t-H)).toReal / (tail μ t).toReal) atTop (𝓝 1) := by
  let F : ℝ → ℝ := fun t => (tail μ t).toReal
  let c := F H
  have hc : 0 < c := ENNReal.toReal_pos (ne_of_gt (hunbounded H)) (measure_ne_top _ _)
  have hsmall : Tendsto (fun t : ℝ => (2/c)*(((μ.prod μ) (residual t)).toReal / F t))
      atTop (𝓝 0) := by
    simpa [F] using hr.const_mul (2/c)
  have hnear : ∀ᶠ t : ℝ in atTop, F t < c/2 := by
    exact (tail_tends_zero μ).eventually (Iio_mem_nhds (by linarith : (0:ℝ) < c/2))
  have hlate : ∀ᶠ t : ℝ in atTop, H ≤ t := eventually_ge_atTop H
  have hb : ∀ᶠ t : ℝ in atTop,
      0 ≤ F (t-H)/F t-1 ∧
      F (t-H)/F t-1 ≤ (2/c)*(((μ.prod μ) (residual t)).toReal / F t) := by
    filter_upwards [hnear,hlate] with t hnt hlt
    have hp : 0 < F t := ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)
    have hi : F t ≤ F (t-H) := ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Ioi_subset_Ioi (by linarith)))
    have hm := ENNReal.toReal_mono (measure_ne_top _ _) (rectangle_le_residual μ (H:=H) (t:=t))
    rw [ENNReal.toReal_mul,interval_mass μ (by linarith : t-H ≤ t),interval_mass μ hlt] at hm
    change (F (t-H)-F t)*(c-F t) ≤ ((μ.prod μ) (residual t)).toReal at hm
    have hx := mul_le_mul_of_nonneg_left (show c/2 ≤ c-F t by linarith) (sub_nonneg.mpr hi)
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by simpa using hi))
    · calc
        _ = (F (t-H)-F t)/F t := by field_simp
        _ ≤ (2/c)*(((μ.prod μ) (residual t)).toReal / F t) := by
          rw [← mul_div_assoc, div_mul_eq_mul_div]
          apply (div_le_div_iff_of_pos_right hp).mpr
          apply (le_div_iff₀ hc).mpr
          nlinarith only [hx.trans hm]
  have hg : Tendsto (fun t : ℝ => F (t-H)/F t-1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
      (hb.mono fun _ h=>h.1) (hb.mono fun _ h=>h.2)
  have ha := hg.add (tendsto_const_nhds (x := (1:ℝ)))
  simpa [F] using ha

end TailResidual

