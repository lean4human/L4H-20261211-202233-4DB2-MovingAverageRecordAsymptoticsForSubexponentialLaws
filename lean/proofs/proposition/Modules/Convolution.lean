import LongTail

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TailResidual

noncomputable def fiberTail (μ ν : Measure ℝ) (t : ℝ) : ENNReal :=
  ∫⁻ x in Iic t, ν (Ioi (t-x)) ∂μ

theorem measurable_tail_shift (ν : Measure ℝ) (t : ℝ) :
    Measurable (fun x : ℝ => ν (Ioi (t-x))) := by
  have h : Measurable (fun x : ℝ => ν (Ioi x)) :=
    Antitone.measurable fun a b hab => measure_mono (Ioi_subset_Ioi hab)
  exact h.comp (measurable_const.sub measurable_id)

theorem exceed_cross (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν (Ioi 0) = 1) (t : ℝ) :
    (μ.prod ν) (exceed t) = μ (Ioi t) + fiberTail μ ν t := by
  rw [Measure.prod_apply (measurable_exceed t)]
  have hfiber (x : ℝ) : Prod.mk x ⁻¹' exceed t = Ioi (t-x) := by
    ext y
    change t < x+y ↔ t-x < y
    constructor <;> intro h <;> linarith
  simp_rw [hfiber]
  rw [← lintegral_add_compl (fun x : ℝ => ν (Ioi (t-x))) measurableSet_Ioi,compl_Ioi]
  unfold fiberTail
  congr 1
  have h : (∫⁻ x in Ioi t, ν (Ioi (t-x)) ∂μ) =
      ∫⁻ _ in Ioi t, (1:ENNReal) ∂μ := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have h1 : 1 ≤ ν (Ioi (t-x)) := by
      rw [← hν]
      exact measure_mono (Ioi_subset_Ioi (by change t<x at hx; linarith))
    exact le_antisymm prob_le_one h1
  rw [h,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul]

end TailResidual

