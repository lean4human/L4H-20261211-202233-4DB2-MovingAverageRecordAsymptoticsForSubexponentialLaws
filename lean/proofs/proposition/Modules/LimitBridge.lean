import Mathlib

open Filter
open scoped Topology

namespace MovingWindowLimit

/-- A uniform pointwise count bound turns the probability of reordering into
a bound on the mean count. The probabilistic lifting supplies the inequality
used here. -/
theorem limit_from_error (p : ℕ) (A : ℝ) (q bad : ℕ → ℝ)
    (hbad : Tendsto bad atTop (𝓝 0))
    (herr : ∀ᶠ (n : ℕ) in atTop, |(n:ℝ)*q n-A| ≤ (p:ℝ)*bad n) :
    Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop (𝓝 A) := by
  have h0 : Tendsto (fun n : ℕ => (p:ℝ)*bad n) atTop (𝓝 0) := by
    simpa using hbad.const_mul (p:ℝ)
  have hdist : Tendsto (fun n : ℕ => |(n:ℝ)*q n-A|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) herr
  exact (tendsto_iff_dist_tendsto_zero).2 (by simpa only [Real.dist_eq] using hdist)

/-- A flexible two-parameter eventual upper bound proves convergence of the
exceptional-event probability, without a uniform-in-parameter choice of n. -/
theorem bad_tends_zero (bad : ℕ → ℝ) (hpos : ∀ n, 0 ≤ bad n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K H : ℝ,
      Real.exp (-K) < ε/4 ∧ 0 ≤ H ∧
      ∀ᶠ n in atTop, bad n ≤ Real.exp (-K) + ε/2) :
    Tendsto bad atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨K,H,hK,_,hb⟩ := h ε hε
  filter_upwards [hb] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpos n)]
  linarith

end MovingWindowLimit

