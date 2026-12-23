import SparreAndersen

namespace PairDifferences

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Law of the difference of two iid draws. -/
noncomputable def law (ν : Measure ℝ) : Measure ℝ :=
  (ν.prod ν).map (fun z : ℝ × ℝ => z.1-z.2)

private theorem measurable_difference : Measurable (fun z : ℝ × ℝ => z.1-z.2) :=
  measurable_fst.sub measurable_snd

theorem probability (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (law ν) := by
  constructor
  simp [law,Measure.map_apply measurable_difference MeasurableSet.univ]

theorem atomless (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    NullSingletonClass (law ν) := by
  constructor
  intro a
  unfold law
  rw [Measure.map_apply measurable_difference (measurableSet_singleton a)]
  let S : Set (ℝ × ℝ) := {z | z.1-z.2=a}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_difference measurable_const
  change (ν.prod ν) S = 0
  rw [Measure.prod_apply hS]
  have he (x : ℝ) : Prod.mk x ⁻¹' S = {x-a} := by
    ext y
    change x-y=a ↔ y=x-a
    constructor <;> intro h <;> linarith
  simp [he]

theorem symmetric (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.map (fun x : ℝ => -x) (law ν) = law ν := by
  unfold law
  rw [Measure.map_map measurable_neg measurable_difference]
  have he : ((fun x : ℝ => -x) ∘ (fun z : ℝ × ℝ => z.1-z.2)) =
      (fun z : ℝ × ℝ => z.1-z.2) ∘ Prod.swap := by
    funext z
    simp
  have hswap : MeasurePreserving Prod.swap (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  rw [he,← Measure.map_map measurable_difference measurable_swap,hswap.map_eq]

/-- The normalized law below the specified threshold. -/
noncomputable def truncated (μ : Measure ℝ) (z : ℝ) : Measure ℝ :=
  (μ (Iio z))⁻¹ • μ.restrict (Iio z)

theorem truncated_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ)
    (hz : μ (Iio z) ≠ 0) : IsProbabilityMeasure (truncated μ z) := by
  constructor
  unfold truncated
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hz (measure_ne_top _ _)]

theorem truncated_atomless (μ : Measure ℝ) [NullSingletonClass μ] (z : ℝ) :
    NullSingletonClass (truncated μ z) := by
  constructor
  intro a
  simp [truncated,Measure.smul_apply]

/-- Product of independent pairs mapped to the iid differences. -/
theorem difference_product {k : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun x : Fin k → ℝ × ℝ => fun j => (x j).1-(x j).2)
      (Measure.pi fun _ : Fin k => ν.prod ν) (Measure.pi fun _ : Fin k => law ν) := by
  have := probability ν
  exact measurePreserving_pi _ _ (f := fun _ => fun z : ℝ × ℝ => z.1-z.2)
    (fun _ => ⟨measurable_difference,rfl⟩)

/-- Select distinct labeled coordinates from an iid product law. -/
theorem select_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : ι ↪ κ) :
    MeasurePreserving (fun x : κ → ℝ => x ∘ f)
      (Measure.pi fun _ : κ => ν) (Measure.pi fun _ : ι => ν) := by
  classical
  let p : κ → Prop := fun k => ∃ i, f i = k
  let e : ι ≃ Subtype p := Equiv.ofBijective (fun i => ⟨f i,⟨i,rfl⟩⟩) (by
    constructor
    · intro i j hij
      exact f.injective (congrArg Subtype.val hij)
    · rintro ⟨k,i,rfl⟩
      exact ⟨i,rfl⟩)
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => ℝ) p
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : κ => ν) p
  have h2 : MeasurePreserving Prod.fst
      ((Measure.pi fun _ : Subtype p => ν).prod (Measure.pi fun _ : Subtype fun k => ¬ p k => ν))
      (Measure.pi fun _ : Subtype p => ν) := measurePreserving_fst
  have h3 := measurePreserving_piCongrLeft (μ := fun _ : ι => ν) (f := e.symm)
  have hm := h3.comp (h2.comp h1)
  have he : ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm : (_ → ℝ) → _)
        ∘ Prod.fst ∘ E) = fun x : κ → ℝ => x ∘ f := by
    funext x i
    have hv := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e.symm (E x).1 (e i)
    rw [Equiv.symm_apply_apply] at hv
    exact hv
  rw [← he]
  exact hm

/-- From 2k disjoint coordinates, take pairwise differences. The resulting law is
the iid product of the symmetric atomless difference law. -/
theorem pair_selection {k : ℕ} {κ : Type*} [Fintype κ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (e : Fin k ⊕ Fin k ↪ κ) :
    MeasurePreserving (fun x : κ → ℝ => fun j => x (e (.inl j)) - x (e (.inr j)))
      (Measure.pi fun _ : κ => ν) (Measure.pi fun _ : Fin k => law ν) := by
  have h1 := select_product ν e
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => ν)
  have h3 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k) (fun _ => ν) (fun _ => ν)).symm
  have h4 := difference_product (k := k) ν
  exact h4.comp (h3.comp (h2.comp h1))

/-- Survival probability for pairwise differences selected from disjoint coordinates. -/
theorem survival_pair_selection {k : ℕ} {κ : Type*} [Fintype κ]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (e : Fin k ⊕ Fin k ↪ κ) :
    ((Measure.pi fun _ : κ => ν)
      ((fun x : κ → ℝ => fun j => x (e (.inl j)) - x (e (.inr j))) ⁻¹'
        SparreAndersen.survivalEvent k)).toReal =
      (k.centralBinom:ℝ)/(4:ℝ)^k := by
  have := probability ν
  have := atomless ν
  have hs : MeasurableSet (SparreAndersen.survivalEvent k) := by
    unfold SparreAndersen.survivalEvent
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (by fun_prop)
  rw [(pair_selection ν e).measure_preimage hs.nullMeasurableSet]
  exact SparreAndersen.survival_probability (law ν) (symmetric ν) k

end PairDifferences

