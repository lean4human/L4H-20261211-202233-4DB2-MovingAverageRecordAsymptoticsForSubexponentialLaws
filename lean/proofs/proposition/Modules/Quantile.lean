import Threshold

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TailResidual

theorem tail_continuousOn (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ContinuousOn (fun t => (tail μ t).toReal) (Ici 0) := by
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi 0) μ :=
    (integrable_const 1).integrableOn
  have hc := h.continuousOn_Ici_primitive_Ioi
  simpa [integral_const, measureReal_def, tail] using hc

theorem exists_tail_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ (Ioi 0) = 1) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
    ∃ t ≥ 0, (tail μ t).toReal = u := by
  have h := (tail_tends_zero μ).eventually (gt_mem_nhds hu)
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  let t := max T 0
  have ht : 0 ≤ t := le_max_right _ _
  have hsmall : (tail μ t).toReal < u := hT t (le_max_left _ _)
  have h0 : (tail μ 0).toReal = 1 := by simp [tail,hμ]
  have hc := (tail_continuousOn μ).mono (show Icc 0 t ⊆ Ici 0 from fun _ hs => hs.1)
  have hu' : u ∈ Icc ((tail μ t).toReal) ((tail μ 0).toReal) := ⟨hsmall.le,h0 ▸ hu1⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht hc hu'
  exact ⟨s,hs.1,he⟩

theorem exists_quantile_sequence (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (K : ℝ) (hK : 0 < K) :
    ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
      ∀ᶠ n in atTop, (tail μ (b n)).toReal = K/(n:ℝ) := by
  have hex (n : ℕ) (hn : K ≤ (n:ℝ)) : ∃ t : ℝ, (tail μ t).toReal = K/(n:ℝ) := by
    have hn0 : 0 < (n:ℝ) := hK.trans_le hn
    obtain ⟨t,_,ht⟩ := exists_tail_eq μ hμ _ (div_pos hK hn0) ((div_le_one hn0).2 hn)
    exact ⟨t,ht⟩
  let b (n : ℕ) : ℝ := if h : K ≤ (n:ℝ) then Classical.choose (hex n h) else 0
  have hb : ∀ᶠ n in atTop, (tail μ (b n)).toReal = K/(n:ℝ) := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop K] with n hn
    simp only [b,dite_eq_left hn]
    exact Classical.choose_spec (hex n hn)
  refine ⟨b,?_,hb⟩
  apply tendsto_atTop.2
  intro L
  have hL : 0 < (tail μ L).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hunbounded L)) (measure_ne_top _ _)
  have hd : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul K
  filter_upwards [hb,hd.eventually (gt_mem_nhds hL)] with n hn hs
  by_contra! hnL
  have hm : (tail μ L).toReal ≤ (tail μ (b n)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hnL.le))
  linarith

end TailResidual

