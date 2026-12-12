import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (μ : MeasureTheory.Measure ℝ),
    MeasureTheory.IsProbabilityMeasure μ →
    (∃ f : ℝ → ENNReal, Measurable f ∧ μ = MeasureTheory.volume.withDensity f) →
    μ (Set.Ioi (0 : ℝ)) = 1 →
    (∀ t : ℝ, 0 < μ (Set.Ioi t)) →
    (let tail : ℝ → ℝ := fun t => (μ (Set.Ioi t)).toReal
     let sumTail : ℝ → ℝ := fun t =>
       ((μ.prod μ) {z : ℝ × ℝ | t < z.1 + z.2}).toReal
     Filter.Tendsto (fun t => sumTail t / tail t) Filter.atTop (nhds (2 : ℝ))) →
    ∀ p : ℕ, 2 ≤ p →
      let recordProbability : ℕ → ℝ := fun n =>
        if p ≤ n then
          (MeasureTheory.Measure.pi (fun _ : Fin n => μ)
            {x : Fin n → ℝ |
              let windowSum : ℕ → ℝ := fun start =>
                Finset.sum (Finset.range p) (fun offset =>
                  if h : start + offset < n then x ⟨start + offset, h⟩ else 0)
              ∀ start : ℕ, start < n - p → windowSum start < windowSum (n - p)}).toReal
        else 0
      let amplitude : ℝ :=
        (Nat.factorial (2 * p - 1) : ℝ) /
          ((2 : ℝ) ^ (2 * p - 2) * (Nat.factorial (p - 1) : ℝ) ^ 2)
      Filter.Tendsto (fun (n : ℕ) => (n : ℝ) * recordProbability n) Filter.atTop (nhds amplitude)
