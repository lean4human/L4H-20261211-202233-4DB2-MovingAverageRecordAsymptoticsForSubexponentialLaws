import OrderGap

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace TailResidual

def strictMaxAt {n : ℕ} (i : Fin (n+2)) : Set (Fin (n+2) → ℝ) :=
  {x | ∀ j, j ≠ i → x j < x i}

def nearMaxAt {n : ℕ} (i : Fin (n+2)) (H L : ℝ) : Set (Fin (n+2) → ℝ) :=
  {x | (∀ j, j ≠ i → x j < x i) ∧
      L ≤ maximumValue (fun j => x (i.succAbove j)) ∧
      x i ≤ maximumValue (fun j => x (i.succAbove j)) + H}

theorem measurable_strictMaxAt {n : ℕ} (i : Fin (n+2)) : MeasurableSet (strictMaxAt i) := by
  simp only [strictMaxAt,ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

theorem measurable_nearMaxAt {n : ℕ} (i : Fin (n+2)) (H L : ℝ) :
    MeasurableSet (nearMaxAt i H L) := by
  have hm : Measurable (fun x : Fin (n+2) → ℝ => maximumValue (fun j => x (i.succAbove j))) :=
    measurable_maximumValue.comp (Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j))
  exact (measurable_strictMaxAt i).inter ((measurableSet_le measurable_const hm).inter
    (measurableSet_le (measurable_pi_apply i) (hm.add measurable_const)))

theorem nearMax_union_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) (H L ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ s ≥ L, (μ (Ioc s (s+H))).toReal ≤ ε*(tail μ s).toReal) :
    ((Measure.pi fun _ : Fin (n+2) => μ) (⋃ i, nearMaxAt i H L)).toReal ≤ ε := by
  let M := Measure.pi fun _ : Fin (n+2) => μ
  have hnear (i : Fin (n+2)) : (M (nearMaxAt i H L)).toReal ≤ ε*(M (strictMaxAt i)).toReal :=
    pair_gap_event_bound μ i H L ε hε h
  have hdis : Pairwise (Function.onFun Disjoint (strictMaxAt (n := n))) := by
    intro i j hij
    rw [Function.onFun,Set.disjoint_left]
    intro x hi hj
    exact lt_asymm (hi j hij.symm) (hj i hij)
  have hsum : (∑ i : Fin (n+2), (M (strictMaxAt i)).toReal) ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
    have hsum' : (∑ i : Fin (n+2), M (strictMaxAt i)) ≤ 1 := by
      calc
        _ = ∑' i, M (strictMaxAt i) := (tsum_fintype (f := fun i : Fin (n+2) => M (strictMaxAt i))).symm
        _ = M (⋃ i,strictMaxAt i) := (measure_iUnion hdis measurable_strictMaxAt).symm
        _ ≤ 1 := prob_le_one
    simpa using ENNReal.toReal_mono (by simp : (1:ENNReal) ≠ ⊤) hsum'
  have hunion := measure_iUnion_le (μ := M) (fun i : Fin (n+2) => nearMaxAt i H L)
  rw [tsum_fintype] at hunion
  have hf : (∑ i : Fin (n+2), M (nearMaxAt i H L)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top _ _)
  have hb := ENNReal.toReal_mono hf hunion
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at hb
  refine hb.trans ?_
  calc
    _ ≤ ∑ i : Fin (n+2), ε*(M (strictMaxAt i)).toReal :=
      Finset.sum_le_sum (fun i _ => hnear i)
    _ = ε*(∑ i : Fin (n+2), (M (strictMaxAt i)).toReal) := by rw [Finset.mul_sum]
    _ ≤ ε := by simpa using mul_le_mul_of_nonneg_left hsum hε

end TailResidual

