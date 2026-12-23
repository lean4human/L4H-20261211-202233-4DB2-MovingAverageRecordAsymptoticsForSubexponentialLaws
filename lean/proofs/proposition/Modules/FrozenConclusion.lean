import LocalAggregateMean
import BadEventLimit

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CyclicWindowCount

theorem exact_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (p : ℕ) (hp : 2 ≤ p)
    (hbad : Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n+2) => μ) (badEvent p)).toReal)
      atTop (𝓝 0)) :
    let q : ℕ → ℝ := fun n =>
      if p ≤ n then ((Measure.pi fun _ : Fin n => μ)
        {x | ∀ start : ℕ, start < n-p → lineScore p x start < lineScore p x (n-p)}).toReal else 0
    Tendsto (fun n : ℕ => (n:ℝ)*q n) atTop
      (𝓝 (((2*p-1).factorial:ℝ) / ((2:ℝ)^(2*p-2) * ((p-1).factorial:ℝ)^2))) := by
  dsimp only
  apply (tendsto_add_atTop_iff_nat 2).1
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hpos : 0 < ε/(p:ℝ) := div_pos hε (by positivity)
  filter_upwards [hbad.eventually (gt_mem_nhds hpos), eventually_ge_atTop (2*p)] with n hn hnp
  have hpn : 2*p-1 ≤ n+2 := by omega
  have hpn' : p ≤ n+2 := by omega
  have h := mean_error_bound (n := n+2) μ (p := p) (by omega) hpn
  have hc := integral_winCount_eq_frozen (n := n+2) μ (p := p) (by omega) hpn'
  have hl := integral_localAggregate_amplitude (n := n+1) μ hp hpn
  dsimp only at h
  rw [hc,hl] at h
  rw [ite_eq_left hpn', Real.dist_eq]
  exact h.trans_lt (by
    have hn' := (lt_div_iff₀ (by positivity : 0 < (p:ℝ))).1 hn
    linarith)

end CyclicWindowCount

