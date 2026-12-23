import LongTail
import CoordinateFibers

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace TailResidual

theorem long_tail_forward (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hr : Tendsto (fun t : ℝ => ((μ.prod μ) (residual t)).toReal / (tail μ t).toReal)
      atTop (𝓝 0)) (H : ℝ) (hH : 0 < H) :
    Tendsto (fun t : ℝ => (tail μ (t+H)).toReal / (tail μ t).toReal) atTop (𝓝 1) := by
  have h := (long_tail_shift μ hunbounded hr H hH).comp
    (tendsto_atTop_add_const_right atTop H tendsto_id)
  have hi := h.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  simpa only [Function.comp_def,id_eq,add_sub_cancel_right, Pi.inv_apply,inv_div,inv_one] using hi

theorem gap_ratio_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hr : Tendsto (fun t : ℝ => ((μ.prod μ) (residual t)).toReal / (tail μ t).toReal)
      atTop (𝓝 0)) (H : ℝ) (hH : 0 < H) :
    Tendsto (fun t : ℝ => (μ (Ioc t (t+H))).toReal / (tail μ t).toReal) atTop (𝓝 0) := by
  have he (t : ℝ) :
      (μ (Ioc t (t+H))).toReal / (tail μ t).toReal =
        1-(tail μ (t+H)).toReal / (tail μ t).toReal := by
    have hn : (tail μ t).toReal ≠ 0 :=
      (ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)).ne'
    rw [interval_mass μ (by linarith),sub_div,div_self hn]
  have h1 : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := h1.sub (long_tail_forward μ hunbounded hr H hH)
  simpa only [he,sub_self] using h

end TailResidual

