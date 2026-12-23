import WindowResidual
import GapUnion

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace TailResidual

theorem measurable_sumExceed (p : ℕ) (t : ℝ) : MeasurableSet (sumExceed (p:=p) t) := by
  unfold sumExceed
  exact measurableSet_lt measurable_const (by fun_prop)

theorem tail_bound_interval (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (t : ℝ) : ((Measure.pi fun _ : Fin n => μ) (Set.pi univ (fun _ => Iic t))).toReal =
      (1-(tail μ t).toReal)^n := by
  have h : μ (Ioi t) + μ (Iic t) = 1 := by
    rw [← measure_union (Ioi_disjoint_Iic le_rfl) measurableSet_Iic,Ioi_union_Iic,measure_univ]
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at h'
  rw [Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  congr 1
  unfold tail
  linarith

def exceptOne {n : ℕ} (L : ℝ) : Set (Fin (n+2) → ℝ) :=
  ⋃ i : Fin (n+2), {x | ∀ j, j ≠ i → x j ≤ L}

theorem exceptOne_mass_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (L : ℝ) :
    ((Measure.pi fun _ : Fin (n+2) => μ) (exceptOne L)).toReal ≤
      ((n:ℝ)+2)*((μ (Iic L)).toReal)^(n+1) := by
  classical
  let M := Measure.pi fun _ : Fin (n+2) => μ
  have hc (i : Fin (n+2)) :
      M {x : Fin (n+2) → ℝ | ∀ j, j ≠ i → x j ≤ L} = (μ (Iic L))^(n+1) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    let A : Set (ℝ × (Fin (n+1) → ℝ)) := univ ×ˢ Set.pi univ (fun _ => Iic L)
    have hA : MeasurableSet A :=
      MeasurableSet.univ.prod (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Iic)
    have he : e ⁻¹' A = {x : Fin (n+2) → ℝ | ∀ j, j ≠ i → x j ≤ L} := by
      ext x
      change (True ∧ ∀ j : Fin (n+1), j ∈ (Set.univ : Set (Fin (n+1))) → x (i.succAbove j) ∈ Iic L) ↔ _
      simp only [mem_univ,true_implies,true_and,mem_Iic]
      constructor
      · intro hx j hj
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
        simpa [hk] using hx k
      · intro hx j
        exact hx _ (Fin.succAbove_ne i j)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) i
    rw [← he,hmp.measure_preimage hA.nullMeasurableSet]
    unfold A
    rw [Measure.prod_prod,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,measure_univ,one_mul]
  have h := measure_iUnion_le (μ:=M) (fun i : Fin (n+2) => {x : Fin (n+2) → ℝ | ∀ j, j ≠ i → x j ≤ L})
  rw [tsum_fintype] at h
  simp_rw [hc] at h
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hf : ((↑(n+2):ENNReal)*(μ (Iic L))^(n+1)) ≠ ⊤ := by finiteness
  have hb := ENNReal.toReal_mono hf h
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow] at hb
  push_cast at hb
  exact hb

theorem exceptOne_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t)) (L : ℝ) :
    Tendsto (fun n : ℕ => ((Measure.pi fun _ : Fin (n+2) => μ) (exceptOne L)).toReal) atTop (𝓝 0) := by
  let c := (μ (Iic L)).toReal
  have h1 : μ (Ioi L) + μ (Iic L) = 1 := by
    rw [← measure_union (Ioi_disjoint_Iic le_rfl) measurableSet_Iic,Ioi_union_Iic,measure_univ]
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at h2
  have hpos := ENNReal.toReal_pos (ne_of_gt (hunbounded L)) (measure_ne_top _ _)
  have hc₀ : 0 ≤ c := ENNReal.toReal_nonneg
  have hc₁ : c < 1 := by dsimp [c]; linarith
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁
  have hp' := tendsto_self_mul_const_pow_of_lt_one hc₀ hc₁
  have hd : Tendsto (fun n : ℕ => ((n:ℝ)+2)*c^(n+1)) atTop (𝓝 0) := by
    have h := (hp'.add (hp.const_mul 2)).mul_const c
    have he (n:ℕ) : (((n:ℝ)+2)*c^(n+1)) = ((n:ℝ)*c^n+2*c^n)*c := by rw [pow_succ]; ring
    simp only [he] 
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Filter.Eventually.of_forall fun n => exceptOne_mass_le μ n L)

end TailResidual
