import GenericMeansAE

namespace SparreAndersenAverage

open Equiv Equiv.Perm
open MeasureTheory Set
open scoped BigOperators ENNReal

/-- The identity order written as a word, with any label permutation applied. -/
def permWord {n : ℕ} (σ : Perm (Fin n)) :
    {l : List (Fin n) // BlockCycles.CompleteWord l} := by
  refine ⟨List.ofFn σ, ?_, ?_⟩
  · exact List.nodup_ofFn.mpr σ.injective
  · intro i
    exact List.mem_ofFn.mpr ⟨σ.symm i,σ.apply_symm_apply i⟩

noncomputable def permWordEquiv (n : ℕ) :
    Perm (Fin n) ≃ {l : List (Fin n) // BlockCycles.CompleteWord l} :=
  Equiv.ofBijective permWord ⟨by
    intro σ τ h
    apply Equiv.ext
    intro i
    have hh := congrArg (fun l => l.val[i.val]?) h
    simpa [permWord,List.getElem?_ofFn,i.isLt] using hh, by
    intro l
    have hset : l.val.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i =>
      List.mem_toFinset.mpr (l.prop.2 i)
    have hlen : l.val.length = n := by
      rw [← List.toFinset_card_of_nodup l.prop.1,hset,Finset.card_univ,Fintype.card_fin]
    let f : Fin n → Fin n := l.val.get ∘ Fin.cast hlen.symm
    have hf : Function.Injective f :=
      (List.nodup_iff_injective_get.mp l.prop.1).comp (Fin.cast_injective _)
    have hs : Function.Surjective f := Finite.surjective_of_injective hf
    let σ : Perm (Fin n) := Equiv.ofBijective f ⟨hf,hs⟩
    refine ⟨σ,Subtype.ext ?_⟩
    change List.ofFn f = l.val
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [f]⟩

/-- Evaluation of an ordered list's prefix sums is measurable. -/
theorem measurable_positiveWord {n : ℕ} (l : List (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | BlockCycles.PositiveWord x l} := by
  unfold BlockCycles.PositiveWord
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const ?_
  induction l.take k with
  | nil => simp
  | cons j js ih => exact (measurable_pi_apply j).add ih

theorem measurable_positiveCycles {n : ℕ} (σ : Perm (Fin n)) :
    MeasurableSet {x : Fin n → ℝ | BlockCycles.PositiveCycles x σ} := by
  unfold BlockCycles.PositiveCycles
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => measurableSet_lt measurable_const ?_
  induction BlockCycles.cycleWord σ i with
  | nil => simp
  | cons j js ih => exact (measurable_pi_apply j).add ih

private theorem positiveWord_comp {n : ℕ} (σ : Perm (Fin n)) (x : Fin n → ℝ) :
    BlockCycles.PositiveWord (x ∘ σ) (permWord (1 : Perm (Fin n))).val ↔
      BlockCycles.PositiveWord x (permWord σ).val := by
  have he : (permWord σ).val = (permWord (1 : Perm (Fin n))).val.map σ := by
    simp only [permWord,List.map_ofFn]
    rfl
  rw [he]
  simp [BlockCycles.PositiveWord,← List.map_take,List.map_map]

theorem measure_positiveWord_eq {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ : Perm (Fin n)) :
    (Measure.pi fun _ : Fin n => μ) {x | BlockCycles.PositiveWord x (permWord σ).val} =
      (Measure.pi fun _ : Fin n => μ) {x | BlockCycles.PositiveWord x (permWord (1 : Perm (Fin n))).val} := by
  let E := {x | BlockCycles.PositiveWord x (permWord (1 : Perm (Fin n))).val}
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have hpre : e ⁻¹' E = {x | BlockCycles.PositiveWord x (permWord σ).val} := by
    ext x
    have he : e x = x ∘ σ := by
      funext i
      have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) σ.symm x (σ i)
      simpa only [e,Function.comp_apply,Equiv.symm_apply_apply] using hh
    change BlockCycles.PositiveWord (e x) _ ↔ _
    rw [he]
    exact positiveWord_comp σ x
  have hm := measurePreserving_piCongrLeft (μ := fun _ : Fin n => μ) (f := σ.symm)
  rw [← hpre]
  exact hm.measure_preimage (measurable_positiveWord _).nullMeasurableSet

private noncomputable def ind {n : ℕ} (s : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  s.indicator (fun _ => 1) x

private theorem integral_ind {n : ℕ} (M : Measure (Fin n → ℝ)) (s : Set (Fin n → ℝ))
    (hs : MeasurableSet s) : (∫ x, ind s x ∂M) = (M s).toReal := by
  simpa [ind,measureReal_def] using integral_indicator_const (μ := M) (1:ℝ) hs

/-- Exchangeability and the finite cycle/word bijection replace the path event
by the average of all positive-cycle events. -/
theorem average_positiveCycles {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ((n+1).factorial : ℝ) *
      ((Measure.pi fun _ : Fin (n+1) => μ)
        {x | BlockCycles.PositiveWord x (permWord (1 : Perm (Fin (n+1)))).val}).toReal =
      ∑ σ : Perm (Fin (n+1)), ((Measure.pi fun _ : Fin (n+1) => μ)
        {x | BlockCycles.PositiveCycles x σ}).toReal := by
  let M := Measure.pi fun _ : Fin (n+1) => μ
  let A (σ : Perm (Fin (n+1))) := {x | BlockCycles.PositiveWord x (permWord σ).val}
  let B (σ : Perm (Fin (n+1))) := {x | BlockCycles.PositiveCycles x σ}
  have hAE : (fun x => ∑ σ, ind (A σ) x) =ᵐ[M] fun x => ∑ σ, ind (B σ) x := by
    filter_upwards [GenericMeansAE.ae_genericMeans (n := n) μ] with x hx
    let e := (permWordEquiv (n+1)).trans (BlockCycles.wordCycleEquiv x hx)
    apply Fintype.sum_equiv e
    intro σ
    have he := BlockCycles.wordCycleEquiv_positive x hx (permWord σ)
    change x ∈ A σ ↔ x ∈ B (e σ) at he
    by_cases h : x ∈ A σ
    · simp [ind,Set.indicator_of_mem h,Set.indicator_of_mem (he.mp h)]
    · simp [ind,Set.indicator_of_notMem h,Set.indicator_of_notMem (he.not.mp h)]
  have hIA (σ : Perm (Fin (n+1))) : Integrable (ind (A σ)) M :=
    (integrable_const 1).indicator (measurable_positiveWord _)
  have hIB (σ : Perm (Fin (n+1))) : Integrable (ind (B σ)) M :=
    (integrable_const 1).indicator (measurable_positiveCycles _)
  have h := integral_congr_ae hAE
  rw [integral_finsetSum _ (fun σ _ => hIA σ),integral_finsetSum _ (fun σ _ => hIB σ)] at h
  have hA (σ : Perm (Fin (n+1))) : (∫ x, ind (A σ) x ∂M) = (M (A σ)).toReal :=
    integral_ind M _ (measurable_positiveWord _)
  have hB (σ : Perm (Fin (n+1))) : (∫ x, ind (B σ) x ∂M) = (M (B σ)).toReal :=
    integral_ind M _ (measurable_positiveCycles _)
  simp_rw [hA,hB] at h
  change (∑ σ, (M (A σ)).toReal) = (∑ σ, (M (B σ)).toReal) at h
  simp_rw [show ∀ σ, M (A σ) = M (A 1) from measure_positiveWord_eq μ] at h
  simpa [Finset.sum_const,Fintype.card_perm,nsmul_eq_mul] using h

end SparreAndersenAverage

