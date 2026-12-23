import Quantile
import BadSingleWindow

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace TailResidual

/-- The sum of any fixed finite iid sample has vanishing upper tail. -/
theorem sumExceed_tends_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℕ) :
    Tendsto (fun H : ℝ =>
      ((Measure.pi fun _ : Fin p => μ) (sumExceed H)).toReal) atTop (𝓝 0) := by
  let M := Measure.pi fun _ : Fin p => μ
  let S : (Fin p → ℝ) → ℝ := fun x => ∑ i, x i
  have hS : Measurable S := by unfold S; fun_prop
  have : IsProbabilityMeasure (M.map S) := by
    constructor
    simp [Measure.map_apply hS MeasurableSet.univ]
  have he (H : ℝ) : M (sumExceed H) = tail (M.map S) H := by
    unfold tail
    rw [Measure.map_apply hS measurableSet_Ioi]
    rfl
  change Tendsto (fun H => (M (sumExceed H)).toReal) atTop (𝓝 0)
  simp_rw [he]
  exact tail_tends_zero (M.map S)

end TailResidual

namespace CyclicWindowCount

/-- At quantiles of size K/(n+2), the probability of a bad window anywhere in
the cycle can be made arbitrarily small by taking a fixed sufficiently large H. -/
theorem badCyclic_eventually_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (TailResidual.exceed t)).toReal /
      (TailResidual.tail μ t).toReal) atTop (𝓝 2))
    (p : ℕ) (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε)
    (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (hquant : ∀ᶠ n in atTop, (TailResidual.tail μ (b n)).toReal = K/((n+2:ℕ):ℝ)) :
    ∃ H > 0, ∀ᶠ n in atTop,
      ((Measure.pi fun _ : Fin (n+2) => μ) (badCyclic (p+1) (b n) H)).toReal < ε := by
  let c := ((p:ℝ)+1)*K
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall := (TailResidual.sumExceed_tends_zero μ p).eventually
    (gt_mem_nhds (div_pos (by linarith : 0 < ε/2) hc))
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.mp hsmall
  let H := max H₀ 1
  have hH : 0 < H := zero_lt_one.trans_le (le_max_right _ _)
  have hrem := hH₀ H (le_max_left _ _)
  change ((Measure.pi fun _ : Fin p => μ) (TailResidual.sumExceed H)).toReal < ε/2/c at hrem
  have hrem' : c * ((Measure.pi fun _ : Fin p => μ) (TailResidual.sumExceed H)).toReal < ε/2 := by
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hc).mp hrem)
  refine ⟨H,hH,?_⟩
  have hratio := ((TailResidual.window_residual_small μ hμ hunbounded hs p).comp hb).eventually
    (gt_mem_nhds (div_pos (by linarith : 0 < ε/2) hK))
  filter_upwards [hquant,hratio,eventually_ge_atTop p] with n hq hr hn
  have hbound := badCyclic_bound (n := n+2) μ p (by omega) (b n) H
  let A := ((Measure.pi fun _ : Fin (p+1) => μ) (TailResidual.windowResidual (b n))).toReal
  let B := ((Measure.pi fun _ : Fin p => μ) (TailResidual.sumExceed H)).toReal
  let N := ((n+2:ℕ):ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  have ht : 0 < (TailResidual.tail μ (b n)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (hunbounded (b n))) (measure_ne_top _ _)
  change A / (TailResidual.tail μ (b n)).toReal < ε/2/K at hr
  have hAr := (div_lt_iff₀ ht).mp hr
  rw [hq] at hAr
  have hA : N*A < ε/2 := by
    calc
      _ < N*((ε/2/K)*(K/N)) := mul_lt_mul_of_pos_left hAr hN
      _ = _ := by field_simp
  change ((Measure.pi fun _ : Fin (n+2) => μ) (badCyclic (p+1) (b n) H)).toReal ≤
    N*(A+((p:ℝ)+1)*(TailResidual.tail μ (b n)).toReal*B) at hbound
  rw [hq] at hbound
  have he : N*(A+((p:ℝ)+1)*(K/N)*B) = N*A+c*B := by
    dsimp [c]
    field_simp
  rw [he] at hbound
  change c*B < ε/2 at hrem'
  linarith

theorem badCyclic_quantile_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (TailResidual.exceed t)).toReal /
      (TailResidual.tail μ t).toReal) atTop (𝓝 2))
    (p : ℕ) (hp : 2 ≤ p) (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε)
    (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (hbq : ∀ᶠ n in atTop, (TailResidual.tail μ (b n)).toReal = K/((n+2:ℕ):ℝ)) :
    ∃ H > 0, ∀ᶠ n in atTop,
      ((Measure.pi fun _ : Fin (n+2) => μ) (badCyclic p (b n) H)).toReal < ε := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  exact badCyclic_eventually_small μ hμ hunbounded hs k K ε hK hε b hb hbq

end CyclicWindowCount

