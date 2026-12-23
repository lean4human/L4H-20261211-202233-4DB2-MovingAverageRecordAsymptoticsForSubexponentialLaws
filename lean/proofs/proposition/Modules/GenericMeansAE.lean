import CoordinateFibers
import SparreAndersenBijection

namespace GenericMeansAE

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Any finite affine form having one nonzero coefficient has an atomless value
under an iid atomless law. -/
theorem affine_null {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (c : Fin (n+1) → ℝ) (i : Fin (n+1)) (hi : c i ≠ 0) (v : ℝ) :
    (Measure.pi fun _ : Fin (n+1) => μ) {x | ∑ j, c j * x j = v} = 0 := by
  let S : Set (Fin (n+1) → ℝ) := {x | ∑ j, c j * x j = v}
  have hs : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  change (Measure.pi fun _ : Fin (n+1) => μ) S = 0
  rw [CoordinateFibers.coordinate_fiber μ i S hs]
  have hf (y : Fin n → ℝ) :
      (fun z : ℝ => i.insertNth z y) ⁻¹' S =
        {(v - ∑ j ∈ Finset.univ.erase i, c j * i.insertNth (α := fun _ => ℝ) 0 y j) / c i} := by
    ext z
    change (∑ j, c j * i.insertNth (α := fun _ => ℝ) z y j) = v ↔ _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have he : (∑ j ∈ Finset.univ.erase i, c j * i.insertNth (α := fun _ => ℝ) z y j) =
        ∑ j ∈ Finset.univ.erase i, c j * i.insertNth (α := fun _ => ℝ) 0 y j := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
      simp
    rw [he,Fin.insertNth_apply_same]
    simp only [mem_singleton_iff]
    rw [eq_div_iff hi]
    constructor <;> intro h <;> linarith
  simp [hf]

/-- All disjoint nonempty subsets have unequal arithmetic means almost surely. -/
theorem ae_finset_means_ne {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n+1) => μ),
      ∀ A B : Finset (Fin (n+1)), A.Nonempty → B.Nonempty → Disjoint A B →
        (∑ j ∈ A, x j) / (A.card:ℝ) ≠ (∑ j ∈ B, x j) / (B.card:ℝ) := by
  rw [ae_all_iff]
  intro A
  rw [ae_all_iff]
  intro B
  by_cases h : A.Nonempty ∧ B.Nonempty ∧ Disjoint A B
  · obtain ⟨ha,hb,hd⟩ := h
    obtain ⟨i,hi⟩ := ha
    have ha : A.Nonempty := ⟨i,hi⟩
    have hib : i ∉ B := fun hh => Finset.disjoint_left.mp hd hi hh
    let c : Fin (n+1) → ℝ := fun j =>
      (if j ∈ A then (B.card:ℝ) else 0) - (if j ∈ B then (A.card:ℝ) else 0)
    have hci : c i ≠ 0 := by
      simp [c,hi,hib,Finset.card_ne_zero.mpr hb]
    have hz := affine_null μ c i hci 0
    rw [ae_iff]
    apply measure_mono_null _ hz
    intro x hx
    push Not at hx
    obtain ⟨_,_,_,he⟩ := hx
    have ha' : (A.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ha
    have hb' : (B.card:ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hb
    have he' := (div_eq_div_iff ha' hb').mp he
    change ∑ j, c j * x j = 0
    unfold c
    simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
    rw [← Finset.sum_filter,← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum]
    nlinarith
  · filter_upwards with x ha hb hd
    exact (h ⟨ha,hb,hd⟩).elim

private theorem list_sum_eq_finset {α : Type*} [DecidableEq α]
    (x : α → ℝ) (l : List α) (hl : l.Nodup) :
    (l.map x).sum = ∑ j ∈ l.toFinset, x j := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha,hs⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,
      Finset.sum_insert (by simpa using ha),ih hs]

theorem ae_genericMeans {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n+1) => μ), BlockCycles.GenericMeans x := by
  filter_upwards [ae_finset_means_ne (n := n) μ] with x hx
  intro u v hu hv hune hvne hdis
  have hu' : u.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil u hune
    exact ⟨a,List.mem_toFinset.mpr ha⟩
  have hv' : v.toFinset.Nonempty := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil v hvne
    exact ⟨a,List.mem_toFinset.mpr ha⟩
  have hd : Disjoint u.toFinset v.toFinset := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => hdis (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂))
  unfold BlockCycles.mean
  rw [list_sum_eq_finset x u hu,list_sum_eq_finset x v hv,
    ← List.toFinset_card_of_nodup hu,← List.toFinset_card_of_nodup hv]
  exact hx _ _ hu' hv' hd

end GenericMeansAE
