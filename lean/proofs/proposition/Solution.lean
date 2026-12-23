import Target
import FinalLimit

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro μ hprob hdensity hpositive hunbounded hsub p hp
  let : MeasureTheory.IsProbabilityMeasure μ := hprob
  have hnull : MeasureTheory.NullSingletonClass μ := by
    obtain ⟨f, _, hf⟩ := hdensity
    rw [hf]
    infer_instance
  let : MeasureTheory.NullSingletonClass μ := hnull
  exact CyclicWindowCount.exact_limit μ p hp
    (CyclicWindowCount.badEvent_tends_zero μ hpositive hunbounded hsub p hp)
