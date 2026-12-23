import Quantile

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TailResidual

theorem measure_union_toReal_le {Ω : Type*} [MeasurableSpace Ω]
    (M : Measure Ω) [IsFiniteMeasure M] (A B : Set Ω) :
    (M (A ∪ B)).toReal ≤ (M A).toReal + (M B).toReal := by
  rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (by finiteness) (measure_union_le _ _)

def smallMaxGap {n : ℕ} (H : ℝ) : Set (Fin (n+2) → ℝ) :=
  ⋃ i : Fin (n+2), {x | x ∈ strictMaxAt i ∧ ∃ j, j ≠ i ∧ x i ≤ x j + H}

theorem smallMaxGap_subset {n : ℕ} (H L : ℝ) :
    smallMaxGap (n := n) H ⊆ (⋃ i, nearMaxAt i H L) ∪ exceptOne L := by
  intro x hx
  obtain ⟨i,hi,j,hji,hgap⟩ := mem_iUnion.mp hx
  let y : Fin (n+1) → ℝ := fun k => x (i.succAbove k)
  by_cases hL : L ≤ maximumValue y
  · apply Or.inl
    refine mem_iUnion.mpr ⟨i,hi,hL,?_⟩
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
    have hm := le_maximumValue y k
    change x (i.succAbove k) ≤ maximumValue y at hm
    rw [hk] at hm
    linarith
  · apply Or.inr
    refine mem_iUnion.mpr ⟨i,?_⟩
    intro j hj
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
    have hm := le_maximumValue y k
    change x (i.succAbove k) ≤ maximumValue y at hm
    rw [hk] at hm
    exact hm.trans (le_of_not_ge hL)

theorem smallMaxGap_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hr : Tendsto (fun t : ℝ => ((μ.prod μ) (residual t)).toReal / (tail μ t).toReal)
      atTop (𝓝 0)) (H : ℝ) (hH : 0 < H) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n+2) => μ) (smallMaxGap H)).toReal)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((gap_ratio_small μ hunbounded hr H hH).eventually (gt_mem_nhds he))
  have hnear (n : ℕ) : ((Measure.pi fun _ : Fin (n+2) => μ) (⋃ i, nearMaxAt i H L)).toReal ≤ ε/2 := by
    apply nearMax_union_bound μ n H L (ε/2) he.le
    intro s hs
    have hp : 0 < (tail μ s).toReal :=
      ENNReal.toReal_pos (ne_of_gt (hunbounded s)) (measure_ne_top _ _)
    exact ((div_lt_iff₀ hp).mp (hL s hs)).le
  filter_upwards [(exceptOne_small μ hunbounded L).eventually (gt_mem_nhds he)] with n hn
  let M := Measure.pi fun _ : Fin (n+2) => μ
  have hb := ENNReal.toReal_mono (measure_ne_top M _) (measure_mono (μ := M) (smallMaxGap_subset (n := n) H L))
  have hu := measure_union_toReal_le M (⋃ i, nearMaxAt i H L) (exceptOne L)
  change dist (M (smallMaxGap H)).toReal 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  linarith [hnear n]

end TailResidual

