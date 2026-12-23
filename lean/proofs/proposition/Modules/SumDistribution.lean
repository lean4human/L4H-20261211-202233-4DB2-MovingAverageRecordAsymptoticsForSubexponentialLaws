import ConvolutionPower

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology MeasureTheory

namespace TailResidual

theorem sumLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.pi (fun _ : Fin (k+1) => μ)).map (fun x => ∑ i, x i) =
      positivePower μ k := by
  induction k with
  | zero =>
    have h := (measurePreserving_eval (fun _ : Fin 1 => μ) (0:Fin 1)).map_eq
    simpa [positivePower,Fin.sum_univ_one,Function.eval] using h
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) => ℝ) (0:Fin (k+2))
    let S : (Fin (k+1) → ℝ) → ℝ := fun x => ∑ i, x i
    have heq : (fun x : Fin (k+2) → ℝ => ∑ i, x i) =
        (fun y : ℝ × (Fin (k+1) → ℝ) => y.1+S y.2) ∘ e := by
      funext x
      rw [Fin.sum_univ_succ]
      rfl
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+2) => μ) 0).map_eq
    rw [heq,← Measure.map_map (by fun_prop) e.measurable]
    change ((Measure.pi (fun _ : Fin (k+2) => μ)).map e).map
      (fun y : ℝ × (Fin (k+1) → ℝ) => y.1+S y.2) = _
    rw [hm]
    change (μ.prod (Measure.pi (fun _ : Fin (k+1) => μ))).map
      (fun y : ℝ × (Fin (k+1) → ℝ) => y.1+S y.2) = _
    rw [positivePower]
    unfold Measure.conv
    have hS : Measurable S := by unfold S; fun_prop
    have hM : (μ.prod (Measure.pi (fun _ : Fin (k+1) => μ))).map
        (Prod.map id S) = μ.prod ((Measure.pi (fun _ : Fin (k+1) => μ)).map S) := by
      rw [← Measure.map_prod_map μ (Measure.pi (fun _ : Fin (k+1) => μ)) measurable_id hS,Measure.map_id]
    rw [ih] at hM
    rw [← hM,Measure.map_map (by fun_prop) (measurable_id.prodMap hS)]
    rfl

theorem sumTail_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal/(tail μ t).toReal)
      atTop (𝓝 2)) (k : ℕ) :
    Tendsto (fun t : ℝ =>
      ((Measure.pi (fun _ : Fin (k+1) => μ)) {x | t < ∑ i, x i}).toReal/(tail μ t).toReal)
      atTop (𝓝 ((k:ℝ)+1)) := by
  have he (t : ℝ) :
      (Measure.pi (fun _ : Fin (k+1) => μ)) {x | t < ∑ i, x i} =
        tail (positivePower μ k) t := by
    rw [tail,← sumLaw μ k,Measure.map_apply (by fun_prop) measurableSet_Ioi]
    rfl
  simpa only [he] using positive_power_limit μ hμ hunbounded hs k

end TailResidual

