import Convolution

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TailResidual

theorem fiberTail_le_measure (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (s : Set ℝ) (t : ℝ) :
    (∫⁻ x in s, ν (Ioi (t-x)) ∂μ) ≤ μ s := by
  calc
    _ ≤ ∫⁻ _ in s, (1:ENNReal) ∂μ := lintegral_mono fun _ => prob_le_one
    _ = _ := by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]

theorem fiber_tail_split (μ ν : Measure ℝ) (t L : ℝ) (hL : 0 ≤ L) :
    fiberTail μ ν t =
      (∫⁻ x in Iic (t-L), ν (Ioi (t-x)) ∂μ) +
        (∫⁻ x in Ioc (t-L) t, ν (Ioi (t-x)) ∂μ) := by
  unfold fiberTail
  have h : Iic (t-L) ∪ Ioc (t-L) t = Iic t := by
    ext x
    change (x ≤ t-L ∨ t-L<x ∧ x≤t) ↔ x≤t
    constructor
    · rintro (h|h)
      · linarith
      · exact h.2
    · intro h
      by_cases hx : x≤t-L
      · exact Or.inl hx
      · exact Or.inr ⟨lt_of_not_ge hx,h⟩
  rw [← h,lintegral_union]
  · exact measurableSet_Ioc
  · rw [Set.disjoint_left]
    intro x h1 h2
    exact not_lt_of_ge h1 h2.1

theorem truncate_compare (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t L b : ℝ) (hb : 0 ≤ b)
    (h : ∀ s ≥ L, (tail ν s).toReal ≤ b*(tail μ s).toReal) :
    (∫⁻ x in Iic (t-L), ν (Ioi (t-x)) ∂μ).toReal ≤
      b*(∫⁻ x in Iic (t-L), μ (Ioi (t-x)) ∂μ).toReal := by
  have hle : (∫⁻ x in Iic (t-L), ν (Ioi (t-x)) ∂μ) ≤
      ∫⁻ x in Iic (t-L), ENNReal.ofReal b * μ (Ioi (t-x)) ∂μ := by
    apply setLIntegral_mono' measurableSet_Iic
    intro x hx
    have he := h (t-x) (by change x ≤ t-L at hx; linarith)
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb]
  rw [lintegral_const_mul' _ _ (by finiteness)] at hle
  have hf : (∫⁻ x in Iic (t-L), μ (Ioi (t-x)) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (fiberTail_le_measure μ μ _ t)
  have hx := ENNReal.toReal_mono (by finiteness) hle
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] at hx

theorem interval_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hr : Tendsto (fun t : ℝ => ((μ.prod μ) (residual t)).toReal / (tail μ t).toReal)
      atTop (𝓝 0)) (L : ℝ) (hL : 0 < L) :
    Tendsto (fun t : ℝ => (μ (Ioc (t-L) t)).toReal / (tail μ t).toReal) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he (t : ℝ) :
      (μ (Ioc (t-L) t)).toReal / (tail μ t).toReal =
        (tail μ (t-L)).toReal / (tail μ t).toReal - 1 := by
    rw [interval_mass μ (by linarith)]
    have hz : (tail μ t).toReal ≠ 0 :=
      (ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)).ne'
    field_simp
  simpa only [he,sub_self] using (long_tail_shift μ hunbounded hr L hL).sub hc

theorem fiber_bound (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t L b : ℝ) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (h : ∀ s ≥ L, (tail ν s).toReal ≤ b*(tail μ s).toReal) :
    (fiberTail μ ν t).toReal ≤ b*(fiberTail μ μ t).toReal + (μ (Ioc (t-L) t)).toReal := by
  have hν := truncate_compare μ ν t L b hb h
  have hf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : Set ℝ) :
      (∫⁻ x in s, ρ (Ioi (t-x)) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (fiberTail_le_measure μ ρ s t)
  rw [fiber_tail_split μ ν t L hL, ENNReal.toReal_add (hf ν _) (hf ν _),
      fiber_tail_split μ μ t L hL, ENNReal.toReal_add (hf μ _) (hf μ _)]
  have hm := ENNReal.toReal_mono (measure_ne_top _ _)
    (fiberTail_le_measure μ ν (Ioc (t-L) t) t)
  have hn : 0 ≤ b * (∫⁻ x in Ioc (t-L) t, μ (Ioi (t-x)) ∂μ).toReal :=
    mul_nonneg hb ENNReal.toReal_nonneg
  linarith

theorem fiber_lower (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t L a : ℝ) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (h : ∀ s ≥ L, a*(tail μ s).toReal ≤ (tail ν s).toReal) :
    a*(fiberTail μ μ t).toReal - a*(μ (Ioc (t-L) t)).toReal ≤ (fiberTail μ ν t).toReal := by
  have hle : (∫⁻ x in Iic (t-L), ENNReal.ofReal a * μ (Ioi (t-x)) ∂μ) ≤
      ∫⁻ x in Iic (t-L), ν (Ioi (t-x)) ∂μ := by
    apply setLIntegral_mono' measurableSet_Iic
    intro x hx
    have he := h (t-x) (by change x ≤ t-L at hx; linarith)
    apply (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ _)).mp
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]
  rw [lintegral_const_mul' _ _ (by finiteness)] at hle
  have hf (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : Set ℝ) :
      (∫⁻ x in s, ρ (Ioi (t-x)) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (fiberTail_le_measure μ ρ s t)
  have hmain := ENNReal.toReal_mono (hf ν _) hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at hmain
  rw [fiber_tail_split μ ν t L hL, ENNReal.toReal_add (hf ν _) (hf ν _),
      fiber_tail_split μ μ t L hL, ENNReal.toReal_add (hf μ _) (hf μ _)]
  have hm := ENNReal.toReal_mono (measure_ne_top _ _)
    (fiberTail_le_measure μ μ (Ioc (t-L) t) t)
  have hmul := mul_le_mul_of_nonneg_left hm ha
  have hn : 0 ≤ (∫⁻ x in Ioc (t-L) t, ν (Ioi (t-x)) ∂μ).toReal := ENNReal.toReal_nonneg
  linarith

end TailResidual
