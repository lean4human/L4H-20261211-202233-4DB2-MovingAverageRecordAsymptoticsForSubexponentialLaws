import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TailResidual

noncomputable def tail (μ : Measure ℝ) (t : ℝ) : ENNReal := μ (Ioi t)
def exceed (t : ℝ) : Set (ℝ × ℝ) := {z | t < z.1+z.2}
def oneLarge (t : ℝ) : Set (ℝ × ℝ) := {z | t < z.1 ∨ t < z.2}
def residual (t : ℝ) : Set (ℝ × ℝ) := {z | t < z.1+z.2 ∧ z.1 ≤ t ∧ z.2 ≤ t}

theorem measurable_exceed (t : ℝ) : MeasurableSet (exceed t) :=
  measurableSet_lt measurable_const (measurable_fst.add measurable_snd)

theorem measurable_oneLarge (t : ℝ) : MeasurableSet (oneLarge t) := by
  change MeasurableSet ({z : ℝ × ℝ | t < z.1} ∪ {z : ℝ × ℝ | t < z.2})
  exact (measurableSet_lt measurable_const measurable_fst).union
    (measurableSet_lt measurable_const measurable_snd)

theorem measurable_residual (t : ℝ) : MeasurableSet (residual t) := by
  convert (measurable_exceed t).inter ((measurable_oneLarge t).compl) using 1
  ext z
  simp [exceed, residual, oneLarge, not_lt, not_or]

theorem tail_tends_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℝ => (tail μ t).toReal) atTop (𝓝 0) := by
  have h := tendsto_measure_Iic_atTop μ
  have h' : Tendsto (fun t : ℝ => (μ (Iic t)).toReal) atTop (𝓝 1) := by
    simpa only [Function.comp_def, measure_univ, ENNReal.toReal_one] using (ENNReal.continuousAt_toReal (by simp : (μ univ) ≠ ⊤)).tendsto.comp h
  have he (t : ℝ) : (tail μ t).toReal = 1-(μ (Iic t)).toReal := by
    have h1 : μ (Ioi t) + μ (Iic t) = 1 := by
      rw [← measure_union (Ioi_disjoint_Iic le_rfl) measurableSet_Iic, Ioi_union_Iic, measure_univ]
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h2
    unfold tail
    linarith
  simp_rw [he]
  convert tendsto_const_nhds.sub h' using 1
  norm_num

theorem oneLarge_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ((μ.prod μ) (oneLarge t)).toReal =
      2*(tail μ t).toReal - (tail μ t).toReal^2 := by
  let A : Set (ℝ × ℝ) := Ioi t ×ˢ univ
  let B : Set (ℝ × ℝ) := univ ×ˢ Ioi t
  have hAB : oneLarge t = A ∪ B := by ext z; simp [A,B,oneLarge]
  have hI : A ∩ B = Ioi t ×ˢ Ioi t := by ext z; simp [A,B]
  have h := measure_union_add_inter (μ := μ.prod μ) A
    (show MeasurableSet B from (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod measurableSet_Ioi)
  rw [← hAB,hI,Measure.prod_prod] at h
  have hA : (μ.prod μ) A = μ (Ioi t) := by simp [A,Measure.prod_prod]
  have hB : (μ.prod μ) B = μ (Ioi t) := by simp [B,Measure.prod_prod]
  rw [hA,hB] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul] at he
  unfold tail
  nlinarith

theorem residual_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpositive : μ (Ioi 0) = 1) (t : ℝ) :
    ((μ.prod μ) (residual t)).toReal =
      ((μ.prod μ) (exceed t)).toReal -
        (2*(tail μ t).toReal-(tail μ t).toReal^2) := by
  let ν := μ.prod μ
  let P : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hP : ν P = 1 := by simp [ν,P,Measure.prod_prod,hpositive]
  have hPae : ∀ᵐ z ∂ν, z ∈ P := by
    rw [ae_iff]
    change ν Pᶜ = 0
    rw [measure_compl (show MeasurableSet P from measurableSet_Ioi.prod measurableSet_Ioi) (by finiteness), hP, measure_univ]
    simp
  have hE : ν (exceed t) = ν (oneLarge t ∪ residual t) := by
    apply measure_congr
    filter_upwards [hPae] with z hz
    change 0 < z.1 ∧ 0 < z.2 at hz
    apply propext
    change t < z.1+z.2 ↔ (t < z.1 ∨ t < z.2) ∨ (t < z.1+z.2 ∧ z.1 ≤ t ∧ z.2 ≤ t)
    constructor
    · intro h
      by_cases h1 : t < z.1
      · exact Or.inl (Or.inl h1)
      by_cases h2 : t < z.2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h,le_of_not_gt h1,le_of_not_gt h2⟩
    · rintro ((h1|h2)|h)
      · linarith [hz.2]
      · linarith [hz.1]
      · exact h.1
  have hD : Disjoint (oneLarge t) (residual t) := by
    rw [Set.disjoint_left]
    intro z hz hr
    rcases hz with h|h
    · exact (not_lt_of_ge hr.2.1) h
    · exact (not_lt_of_ge hr.2.2) h
  rw [measure_union hD (measurable_residual t)] at hE
  have hR := congrArg ENNReal.toReal hE
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR
  have hm := oneLarge_mass μ t
  change ((μ.prod μ) (exceed t)).toReal =
    ((μ.prod μ) (oneLarge t)).toReal + ((μ.prod μ) (residual t)).toReal at hR
  linarith

theorem residual_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpositive : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal / (tail μ t).toReal)
      atTop (𝓝 2)) :
    Tendsto (fun t : ℝ => ((μ.prod μ) (residual t)).toReal / (tail μ t).toReal)
      atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℝ => (2:ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have h := (hs.sub hc).add (tail_tends_zero μ)
  have he (t : ℝ) :
      ((μ.prod μ) (residual t)).toReal / (tail μ t).toReal =
        ((μ.prod μ) (exceed t)).toReal / (tail μ t).toReal - 2 +
          (tail μ t).toReal := by
    have hp : 0 < (tail μ t).toReal :=
      ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)
    rw [residual_mass μ hpositive]
    field_simp
    ring
  simpa only [he, sub_self, zero_add] using h

end TailResidual

