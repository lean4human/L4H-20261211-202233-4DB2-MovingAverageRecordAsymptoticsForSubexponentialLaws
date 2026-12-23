import Mathlib

namespace CoordinateFibers

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Remove a single coordinate from a finite iid vector and integrate the resulting
measurable fibers over the remaining coordinates. -/
theorem coordinate_fiber {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin (n+1)) (S : Set (Fin (n+1) → ℝ)) (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin (n+1) => μ) S =
      ∫⁻ y : Fin n → ℝ, μ ((fun z : ℝ => i.insertNth z y) ⁻¹' S)
        ∂(Measure.pi fun _ : Fin n => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let T := e.symm ⁻¹' S
  have ht : MeasurableSet T := e.symm.measurable hS
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  have he : e ⁻¹' T = S := by ext x; simp [T]
  calc
    _ = (Measure.pi fun _ : Fin (n+1) => μ) (e ⁻¹' T) := by rw [he]
    _ = (μ.prod (Measure.pi fun _ : Fin n => μ)) T := hp.measure_preimage ht.nullMeasurableSet
    _ = _ := by
      rw [Measure.prod_apply_symm ht]
      rfl

private theorem insertNth_fixed {n : ℕ} (i j : Fin (n+1)) (h : j ≠ i)
    (y : Fin n → ℝ) (z : ℝ) :
    i.insertNth (α := fun _ => ℝ) z y j = i.insertNth (α := fun _ => ℝ) 0 y j := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp

/-- Equality between sums over distinct finite coordinate sets has measure zero
under an atomless iid law. -/
theorem distinct_sums_null {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (A B : Finset (Fin (n+1))) (i : Fin (n+1)) (ha : i ∈ A) (hb : i ∉ B) :
    (Measure.pi fun _ : Fin (n+1) => μ)
      {x | (∑ j ∈ A, x j) = ∑ j ∈ B, x j} = 0 := by
  let S : Set (Fin (n+1) → ℝ) := {x | (∑ j ∈ A, x j) = ∑ j ∈ B, x j}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  change (Measure.pi fun _ : Fin (n+1) => μ) S = 0
  rw [coordinate_fiber μ i S hS]
  have hf (y : Fin n → ℝ) :
      (fun z : ℝ => i.insertNth z y) ⁻¹' S =
        { (∑ j ∈ B, i.insertNth (α := fun _ => ℝ) 0 y j) -
          ∑ j ∈ A.erase i, i.insertNth (α := fun _ => ℝ) 0 y j } := by
    ext z
    change (∑ j ∈ A, i.insertNth z y j) = (∑ j ∈ B, i.insertNth z y j) ↔ _
    rw [← Finset.sum_erase_add _ _ ha]
    have h1 : (∑ j ∈ A.erase i, i.insertNth z y j) =
      ∑ j ∈ A.erase i, i.insertNth (α := fun _ => ℝ) 0 y j := Finset.sum_congr rfl
        (fun j hj => insertNth_fixed i j (Finset.mem_erase.mp hj).1 y z)
    have h2 : (∑ j ∈ B, i.insertNth z y j) =
      ∑ j ∈ B, i.insertNth (α := fun _ => ℝ) 0 y j := Finset.sum_congr rfl
        (fun j hj => insertNth_fixed i j (fun he => hb (he ▸ hj)) y z)
    rw [h1,h2,Fin.insertNth_apply_same]
    simp only [mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp [hf]

/-- Distinct coordinates of an atomless iid vector are unequal almost surely. -/
theorem ae_coordinate_injective {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n+1) => μ), Function.Injective x := by
  have h (i j : Fin (n+1)) : ∀ᵐ x ∂(Measure.pi fun _ : Fin (n+1) => μ),
      x i = x j → i = j := by
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ _ => hij)
    · have hnull := distinct_sums_null μ {i} {j} i (by simp) (by simpa using hij)
      simpa only [Finset.sum_singleton, hij, imp_false, ae_iff, not_not] using hnull
  simpa only [Function.Injective,ae_all_iff] using h

/-- The unique strict maximum determines a full-measure partition by its index. -/
theorem ae_exists_strict_maximum {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n+1) => μ),
      ∃! i : Fin (n+1), ∀ j, j ≠ i → x j < x i := by
  filter_upwards [ae_coordinate_injective (n := n) μ] with x hx
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x ⟨0, Finset.mem_univ _⟩
  have hm : ∀ j, j ≠ i → x j < x i := fun j hj =>
    lt_of_le_of_ne (hi j (Finset.mem_univ _)) (fun h => hj (hx h))
  refine ⟨i,hm,?_⟩
  intro j hj
  by_contra h
  exact (lt_asymm (hm j h) (hj i (Ne.symm h))).elim

/-- Splitting the product at a specified strict maximum gives the corresponding
restricted-product measure at every value of that coordinate. -/
theorem strict_maximum_fiber {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin (n+1)) (S : Set (Fin (n+1) → ℝ)) (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin (n+1) => μ)
      (S ∩ {x | ∀ j, j ≠ i → x j < x i}) =
    ∫⁻ z : ℝ, (Measure.pi (fun _ : Fin n => μ.restrict (Iio z)))
      ((fun y : Fin n → ℝ => i.insertNth z y) ⁻¹' S) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let T := e.symm ⁻¹' (S ∩ {x | ∀ j, j ≠ i → x j < x i})
  have hmax : MeasurableSet {x : Fin (n+1) → ℝ | ∀ j, j ≠ i → x j < x i} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  have ht : MeasurableSet T := e.symm.measurable (hS.inter hmax)
  have he : e ⁻¹' T = S ∩ {x | ∀ j, j ≠ i → x j < x i} := by ext x; simp [T]
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  rw [← he, hp.measure_preimage ht.nullMeasurableSet, Measure.prod_apply ht]
  apply lintegral_congr
  intro z
  have hz : Prod.mk z ⁻¹' T = ((fun y : Fin n → ℝ => i.insertNth z y) ⁻¹' S) ∩
      Set.pi Set.univ (fun _ : Fin n => Iio z) := by
    ext y
    change (i.insertNth z y ∈ S ∧ ∀ j, j ≠ i →
      i.insertNth (α := fun _ => ℝ) z y j < i.insertNth (α := fun _ => ℝ) z y i) ↔ _
    rw [Fin.insertNth_apply_same]
    simp only [mem_inter_iff, mem_preimage, mem_pi, mem_univ, true_implies, mem_Iio]
    constructor
    · rintro ⟨h,hmax'⟩
      exact ⟨h,fun j => by simpa using hmax' _ (Fin.succAbove_ne i j)⟩
    · rintro ⟨h, hy⟩
      refine ⟨h,fun j hj => ?_⟩
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using hy k
  rw [hz, ← Measure.restrict_apply (hS.preimage (by fun_prop)), Measure.restrict_pi_pi]

end CoordinateFibers

