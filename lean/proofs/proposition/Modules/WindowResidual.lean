import SumDistribution

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace TailResidual

def maxExceed {p : ℕ} (t : ℝ) : Set (Fin p → ℝ) :=
  {x | ∃ i, t < x i}

def sumExceed {p : ℕ} (t : ℝ) : Set (Fin p → ℝ) :=
  {x | t < ∑ i, x i}

def windowResidual {p : ℕ} (t : ℝ) : Set (Fin p → ℝ) :=
  sumExceed t \ maxExceed t

theorem measurable_maxExceed (p : ℕ) (t : ℝ) : MeasurableSet (maxExceed (p := p) t) := by
  simp only [maxExceed, ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

theorem maxExceed_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℕ) (t : ℝ) :
    ((Measure.pi fun _ : Fin p => μ) (maxExceed t)).toReal =
      1-(1-(tail μ t).toReal)^p := by
  let M := Measure.pi fun _ : Fin p => μ
  have he : (maxExceed (p := p) t)ᶜ = Set.pi univ (fun _ : Fin p => Iic t) := by
    ext x
    simp only [mem_compl_iff,maxExceed,mem_ofPred_eq,not_exists,not_lt,Set.mem_pi,mem_univ,
      true_implies,mem_Iic]
  have hp : M (maxExceed t) + M ((maxExceed t)ᶜ) = 1 := by
    rw [measure_compl (measurable_maxExceed p t) (measure_ne_top _ _),measure_univ,
      add_tsub_cancel_of_le prob_le_one]
  have hi : (μ (Iic t)).toReal = 1-(tail μ t).toReal := by
    have h : μ (Ioi t) + μ (Iic t) = 1 := by
      rw [← measure_union (Ioi_disjoint_Iic le_rfl) measurableSet_Iic,Ioi_union_Iic,measure_univ]
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at h'
    unfold tail
    linarith
  rw [he] at hp
  change M (maxExceed t) + (Measure.pi fun _ : Fin p => μ)
    (Set.pi univ (fun _ : Fin p => Iic t)) = 1 at hp
  rw [Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  have h := congrArg ENNReal.toReal hp
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),ENNReal.toReal_pow,hi,ENNReal.toReal_one] at h
  change (M (maxExceed t)).toReal = _
  linarith

theorem max_ratio_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℕ)
    (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t)) :
    Tendsto (fun t : ℝ => ((Measure.pi fun _ : Fin p => μ) (maxExceed t)).toReal /
      (tail μ t).toReal) atTop (𝓝 (p:ℝ)) := by
  let f : ℝ → ℝ := fun z => ∑ i ∈ Finset.range p, (1-z)^i
  have hf : Continuous f := by unfold f; fun_prop
  have h := hf.continuousAt.tendsto.comp (tail_tends_zero μ)
  have he (t : ℝ) :
      ((Measure.pi fun _ : Fin p => μ) (maxExceed t)).toReal / (tail μ t).toReal =
        f ((tail μ t).toReal) := by
    rw [maxExceed_mass]
    have hz : 0 < (tail μ t).toReal :=
      ENNReal.toReal_pos (ne_of_gt (hunbounded t)) (measure_ne_top _ _)
    apply (div_eq_iff hz.ne').2
    unfold f
    have hg := geom_sum_mul (1-(tail μ t).toReal) p
    have hsub : 1-(tail μ t).toReal-1 = -(tail μ t).toReal := by ring
    rw [hsub] at hg
    linarith
  rw [show f 0 = (p:ℝ) by simp [f]] at h
  simpa only [he,Function.comp_def] using h

theorem ae_positive_sample (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ioi 0) = 1) (p : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin p => μ), ∀ i : Fin p, 0 < x i := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have h : μ (Iic (0:ℝ)) = 0 := by
    rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top _ _),hμ,measure_univ,tsub_self]
  have he : {x : Fin p → ℝ | ¬0 < x i} = (Function.eval i) ⁻¹' Iic 0 := by
    ext x
    simp [Function.eval]
  rw [he]
  rw [(measurePreserving_eval (fun _ : Fin p => μ) i).measure_preimage measurableSet_Iic.nullMeasurableSet]
  exact h

theorem window_residual_mass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ioi 0) = 1) (p : ℕ) (t : ℝ) :
    ((Measure.pi fun _ : Fin p => μ) (windowResidual t)).toReal =
      ((Measure.pi fun _ : Fin p => μ) (sumExceed t)).toReal -
      ((Measure.pi fun _ : Fin p => μ) (maxExceed t)).toReal := by
  let M := Measure.pi fun _ : Fin p => μ
  have hE : M (sumExceed t) = M (windowResidual t ∪ maxExceed t) := by
    apply measure_congr
    filter_upwards [ae_positive_sample μ hμ p] with x hx
    apply propext
    constructor
    · intro h
      by_cases hm : x ∈ maxExceed t
      · exact Or.inr hm
      · exact Or.inl ⟨h,hm⟩
    · rintro (h|h)
      · exact h.1
      · obtain ⟨j,hj⟩ := h
        exact hj.trans_le (Finset.single_le_sum (f := x) (fun i _ => (hx i).le) (Finset.mem_univ j))
  have hd : Disjoint (windowResidual (p:=p) t) (maxExceed t) := Set.disjoint_sdiff_left
  rw [measure_union hd (measurable_maxExceed p t)] at hE
  have he := congrArg ENNReal.toReal hE
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at he
  change (M (windowResidual t)).toReal = _
  linarith

theorem window_residual_small (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Ioi 0) = 1) (hunbounded : ∀ t : ℝ, 0 < μ (Ioi t))
    (hs : Tendsto (fun t : ℝ => ((μ.prod μ) (exceed t)).toReal/(tail μ t).toReal)
      atTop (𝓝 2)) (k : ℕ) :
    Tendsto (fun t : ℝ => ((Measure.pi fun _ : Fin (k+1) => μ) (windowResidual t)).toReal /
      (tail μ t).toReal) atTop (𝓝 0) := by
  have h1 := sumTail_limit μ hμ hunbounded hs k
  have h2 := max_ratio_limit μ (k+1) hunbounded
  have he (t : ℝ) :
      ((Measure.pi fun _ : Fin (k+1) => μ) (windowResidual t)).toReal / (tail μ t).toReal =
        ((Measure.pi fun _ : Fin (k+1) => μ) (sumExceed t)).toReal / (tail μ t).toReal -
        ((Measure.pi fun _ : Fin (k+1) => μ) (maxExceed t)).toReal / (tail μ t).toReal := by
    rw [window_residual_mass μ hμ,sub_div]
  have hh := h1.sub h2
  change Tendsto (fun t : ℝ =>
    ((Measure.pi fun _ : Fin (k+1) => μ) (sumExceed t)).toReal / (tail μ t).toReal -
    ((Measure.pi fun _ : Fin (k+1) => μ) (maxExceed t)).toReal / (tail μ t).toReal)
    atTop (𝓝 ((k:ℝ)+1-((k+1:ℕ):ℝ))) at hh
  rw [Nat.cast_succ,sub_self] at hh
  simpa only [he] using hh

end TailResidual

