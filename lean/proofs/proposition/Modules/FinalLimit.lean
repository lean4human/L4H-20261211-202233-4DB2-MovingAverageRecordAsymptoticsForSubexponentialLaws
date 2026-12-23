import BadEventLimit
import BadWindowQuantile
import FrozenConclusion

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CyclicWindowCount

open TailResidual

theorem badEvent_tends_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal / (tail μ t).toReal)
      atTop (𝓝 2)) (p : ℕ) (hp : 2 ≤ p) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n+2) => μ) (badEvent p)).toReal)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : 0 < ε/3 := by positivity
  have hexp := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hexp.eventually (gt_mem_nhds he))
  let K := max T 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKe : Real.exp (-K) < ε/3 := hT K (le_max_left _ _)
  obtain ⟨a,ha,haq⟩ := exists_quantile_sequence μ hμ hunbounded K hK
  let b := fun n : ℕ => a (n+2)
  have hb : Tendsto b atTop atTop := ha.comp (tendsto_add_atTop_nat 2)
  have hbq : ∀ᶠ n in atTop, (tail μ (b n)).toReal = K/((n+2:ℕ):ℝ) :=
    (tendsto_add_atTop_nat 2).eventually haq
  obtain ⟨H,hH,hW⟩ := badCyclic_quantile_small μ hμ hunbounded hs p hp K (ε/3) hK he b hb hbq
  have hg := smallMaxGap_limit μ hunbounded (residual_small μ hμ hunbounded hs) H hH
  have hnK : ∀ᶠ n : ℕ in atTop, K ≤ ((n+2:ℕ):ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)).eventually_ge_atTop K
  filter_upwards [hbq,hW,hg.eventually (gt_mem_nhds he),hnK,eventually_ge_atTop p]
    with n hnq hnW hng hnK hnp
  let M := Measure.pi fun _ : Fin (n+2) => μ
  have hbound := badEvent_mass_bound μ n p hμ (by omega) (b n) H
  have hall := allBelow_quantile_bound μ (n+2) K (b n) hnK hnq
  change dist (M (badEvent p)).toReal 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  dsimp only at hbound
  linarith

end CyclicWindowCount

