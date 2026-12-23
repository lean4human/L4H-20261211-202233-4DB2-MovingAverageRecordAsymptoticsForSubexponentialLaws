import ConditionalLocalRecord
import Amplitude

namespace CyclicWindowCount

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {n p : ℕ} [NeZero (n+1)]

private theorem integral_local_record_on_leader (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (m : ZMod (n+1)) (hp : 2 ≤ p) {j : ℕ} (hpj : j < p)
    (hpn : 2*p-1 ≤ n+1) :
    (∫ x, (strictLeader m).indicator
      (fun y => ({x : Fin (n+1) → ℝ | LocalRecord (windowScore p x) m j}).indicator
        (fun _ => (1:ℝ)) y) x ∂(Measure.pi fun _ : Fin (n+1) => μ)) =
      MovingWindowAmplitude.mass j *
        ((Measure.pi fun _ : Fin (n+1) => μ) (strictLeader m)).toReal := by
  let A := {x : Fin (n+1) → ℝ | LocalRecord (windowScore p x) m j}
  let M := Measure.pi fun _ : Fin (n+1) => μ
  have hA := measurable_localRecord (p := p) m j
  have hEq : (strictLeader m).indicator (A.indicator (fun _ => (1:ℝ))) =
      (A ∩ strictLeader m).indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ strictLeader m <;>
      simp [ha,hb]
  change (∫ x, (strictLeader m).indicator (A.indicator fun _ => (1:ℝ)) x ∂M) = _
  rw [hEq,integral_indicator_const _ (hA.inter (measurable_strictLeader m))]
  simp only [smul_eq_mul,mul_one,measureReal_def]
  rw [show M (A ∩ strictLeader m) = _ from local_record_joint_measure μ m hp hpj hpn,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (j.centralBinom:ℝ)/(4:ℝ)^j)]
  rfl

private theorem leader_measures_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∑ m : ZMod (n+1), ((Measure.pi fun _ : Fin (n+1) => μ) (strictLeader m)).toReal = 1 := by
  let M := Measure.pi fun _ : Fin (n+1) => μ
  have hs : Pairwise (fun i j : ZMod (n+1) => Disjoint (strictLeader i) (strictLeader j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact (lt_asymm (hi j hij.symm) (hj i hij)).elim
  have hU : M (⋃ m : ZMod (n+1), strictLeader m) = 1 := by
    have ha : ∀ᵐ x ∂M, x ∈ ⋃ m : ZMod (n+1), strictLeader m := by
      filter_upwards [ae_strictLeader_exists (n := n+1) μ] with x hx
      exact mem_iUnion.mpr hx
    have hzero : M (⋃ m : ZMod (n+1), strictLeader m)ᶜ = 0 := ae_iff.mp ha
    have hcomp := measure_compl (μ := M) (MeasurableSet.iUnion measurable_strictLeader) (measure_ne_top _ _)
    rw [hzero,measure_univ] at hcomp
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcomp.symm)
  have hsum : ∑ m : ZMod (n+1), M (strictLeader m) = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _),
      ← MeasureTheory.measure_iUnion hs measurable_strictLeader]
    exact hU
  have hr := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),ENNReal.toReal_one] at hr
  exact hr

/-- Exact mean of the local record aggregate for every n+1≥2p−1. -/
theorem integral_localAggregate (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hp : 2 ≤ p) (hpn : 2*p-1 ≤ n+1) :
    (∫ x, localAggregate p x ∂(Measure.pi fun _ : Fin (n+1) => μ)) =
      ∑ j ∈ Finset.range p, MovingWindowAmplitude.mass j := by
  let M := Measure.pi fun _ : Fin (n+1) => μ
  change (∫ x, localAggregate p x ∂M) = _
  unfold localAggregate
  rw [integral_finsetSum _ (fun m _ =>
    (integrable_localCount (p := p) μ m).indicator (measurable_strictLeader m))]
  have h (m : ZMod (n+1)) :
      (∫ x, (strictLeader m).indicator (fun y => (localCount p (windowScore p y) m : ℝ)) x ∂M) =
      (∑ j ∈ Finset.range p, MovingWindowAmplitude.mass j) * (M (strictLeader m)).toReal := by
    have he : (strictLeader m).indicator (fun y => (localCount p (windowScore p y) m : ℝ)) =
        fun x => ∑ j ∈ Finset.range p, (strictLeader m).indicator
          (fun y => ({x : Fin (n+1) → ℝ | LocalRecord (windowScore p x) m j}).indicator
            (fun _ => (1:ℝ)) y) x := by
      funext x
      by_cases hm : x ∈ strictLeader m
      · simp [hm,Set.indicator_of_mem,localCount_eq_sum]
      · simp [hm,Set.indicator_of_notMem]
    rw [he,integral_finsetSum]
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj =>
        integral_local_record_on_leader μ m hp (Finset.mem_range.mp hj) hpn)
    · intro j _
      exact ((integrable_const 1).indicator (measurable_localRecord (p := p) m j)).indicator
        (measurable_strictLeader m)
  calc
    _ = ∑ m : ZMod (n+1), (∑ j ∈ Finset.range p, MovingWindowAmplitude.mass j) *
        (M (strictLeader m)).toReal := Finset.sum_congr rfl (fun m _ => h m)
    _ = _ := by rw [← Finset.mul_sum,leader_measures_sum μ,mul_one]

/-- Closed factorial amplitude for the local aggregate, matching the problem's amplitude. -/
theorem integral_localAggregate_amplitude (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hp : 2 ≤ p) (hpn : 2*p-1 ≤ n+1) :
    (∫ x, localAggregate p x ∂(Measure.pi fun _ : Fin (n+1) => μ)) =
      ((2*p-1).factorial:ℝ) / ((2:ℝ)^(2*p-2) * ((p-1).factorial:ℝ)^2) := by
  rw [integral_localAggregate μ hp hpn]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [MovingWindowAmplitude.factorial_amplitude]
  have h1 : 2*(k+1)-1 = 2*k+1 := by omega
  have h2 : 2*(k+1)-2 = 2*k := by omega
  rw [h1,h2,pow_mul]
  norm_num

end CyclicWindowCount
