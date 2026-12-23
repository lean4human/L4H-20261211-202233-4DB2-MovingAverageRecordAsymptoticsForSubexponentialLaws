import LocalRecordIncrements

namespace CyclicWindowCount

open MeasureTheory Set
open scoped BigOperators ENNReal

private theorem pi_normalized_restrict {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (z : ℝ) (hz : μ (Iio z) ≠ 0) :
    (Measure.pi fun _ : Fin n => μ.restrict (Iio z)) =
      (μ (Iio z))^n • Measure.pi (fun _ : Fin n => PairDifferences.truncated μ z) := by
  have := PairDifferences.truncated_probability μ z hz
  let F := μ (Iio z)
  let ν := PairDifferences.truncated μ z
  have he : μ.restrict (Iio z) = F • ν := by
    unfold ν PairDifferences.truncated F
    rw [smul_smul,ENNReal.mul_inv_cancel hz (measure_ne_top _ _),one_smul]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [he, Measure.smul_apply,smul_eq_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

variable {n p : ℕ} [NeZero (n+1)]

/-- The backward-pair embedding descends through deletion of the center vertex. -/
noncomputable def removedPairs (hpj : j < p) (hpn : 2*p-1 ≤ n+1) (m : ZMod (n+1)) :
    Fin j ⊕ Fin j ↪ Fin n := by
  have h (k : Fin j ⊕ Fin j) : ∃ i : Fin n, (atFin m).succAbove i =
      backwardsPairs hpj hpn m k := Fin.exists_succAbove_eq (backwardsPairs_ne_center hpj hpn m k)
  refine ⟨fun k => Classical.choose (h k),?_⟩
  intro k l he
  apply (backwardsPairs hpj hpn m).injective
  exact (Classical.choose_spec (h k)).symm.trans
    ((congrArg (atFin m).succAbove he).trans (Classical.choose_spec (h l)))

private theorem removedPairs_spec (hpj : j < p) (hpn : 2*p-1 ≤ n+1) (m : ZMod (n+1))
    (k : Fin j ⊕ Fin j) :
    (atFin m).succAbove (removedPairs hpj hpn m k) = backwardsPairs hpj hpn m k :=
  Classical.choose_spec (Fin.exists_succAbove_eq (backwardsPairs_ne_center hpj hpn m k))

/-- The strict-local-record event in the fiber at the center vertex depends only
on the reversed differences of disjoint pairs of the remaining coordinates. -/
theorem local_record_fiber_eq (m : ZMod (n+1)) (z : ℝ) (hp : 0 < p) (hpj : j < p)
    (hpn : 2*p-1 ≤ n+1) :
    ((fun y : Fin n → ℝ => (atFin m).insertNth z y) ⁻¹'
      {x | LocalRecord (windowScore p x) m j}) =
      ((fun y : Fin n → ℝ => fun k : Fin j => y (removedPairs hpj hpn m (.inl k)) -
        y (removedPairs hpj hpn m (.inr k))) ⁻¹' SparreAndersen.survivalEvent j) := by
  ext y
  rw [mem_preimage,mem_preimage]
  have he := localRecord_iff_backward_survival ((atFin m).insertNth z y) m hp hpj hpn
  have hr : (fun k : Fin j => (atFin m).insertNth (α := fun _ => ℝ) z y
      (backwardsPairs hpj hpn m (.inl k)) - (atFin m).insertNth (α := fun _ => ℝ) z y
      (backwardsPairs hpj hpn m (.inr k))) =
      (fun k : Fin j => y (removedPairs hpj hpn m (.inl k)) - y (removedPairs hpj hpn m (.inr k))) := by
    funext k
    rw [← removedPairs_spec hpj hpn m (.inl k),← removedPairs_spec hpj hpn m (.inr k)]
    simp
  rw [hr] at he
  exact he

/-- Exact unnormalized conditional probability for one local record after fixing the
center coordinate and restricting all other coordinates below it. -/
theorem local_record_fiber_measure (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (m : ZMod (n+1)) (z : ℝ) (hp : 2 ≤ p) (hpj : j < p) (hpn : 2*p-1 ≤ n+1) :
    ((Measure.pi fun _ : Fin n => μ.restrict (Iio z))
      ((fun y : Fin n → ℝ => (atFin m).insertNth z y) ⁻¹'
        {x | LocalRecord (windowScore p x) m j})) =
      (μ (Iio z))^n * ENNReal.ofReal ((j.centralBinom:ℝ)/(4:ℝ)^j) := by
  by_cases hz : μ (Iio z) = 0
  · have hn : n ≠ 0 := by omega
    have hu : (Measure.pi fun _ : Fin n => μ.restrict (Iio z)) univ = 0 := by
      rw [Measure.pi_univ]
      simp [hz,Finset.prod_const,Fintype.card_fin,zero_pow hn]
    rw [hz,zero_pow hn,zero_mul]
    exact measure_mono_null (Set.subset_univ _) hu
  · let ν := PairDifferences.truncated μ z
    have := PairDifferences.truncated_probability μ z hz
    have := PairDifferences.truncated_atomless μ z
    rw [local_record_fiber_eq m z (by omega) hpj hpn, pi_normalized_restrict μ z hz,
      Measure.smul_apply,smul_eq_mul]
    have he := PairDifferences.survival_pair_selection ν (removedPairs hpj hpn m)
    rw [← he,ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem strictLeader_eq_fin (m : ZMod (n+1)) :
    strictLeader m = {x | ∀ i : Fin (n+1), i ≠ atFin m → x i < x (atFin m)} := by
  ext x
  constructor
  · intro h i hi
    have he : atFin ((i.val : ℕ) : ZMod (n+1)) = i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    have hne : ((i.val : ℕ) : ZMod (n+1)) ≠ m := by
      intro h
      exact hi (he.symm.trans (congrArg atFin h))
    have hh := h _ hne
    change x (atFin ((i.val : ℕ) : ZMod (n+1))) < x (atFin m) at hh
    rwa [he] at hh
  · intro h i hi
    have hne : atFin i ≠ atFin m := by
      intro hh
      exact hi (ZMod.val_injective _ (congrArg Fin.val hh))
    exact h _ hne

/-- Conditioning on the strict leader gives the universal local record probability,
independent of the location and value of the maximum. -/
theorem local_record_joint_measure (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (m : ZMod (n+1)) (hp : 2 ≤ p) (hpj : j < p) (hpn : 2*p-1 ≤ n+1) :
    (Measure.pi fun _ : Fin (n+1) => μ)
      ({x | LocalRecord (windowScore p x) m j} ∩ strictLeader m) =
      ENNReal.ofReal ((j.centralBinom:ℝ)/(4:ℝ)^j) *
        (Measure.pi fun _ : Fin (n+1) => μ) (strictLeader m) := by
  rw [strictLeader_eq_fin m, CoordinateFibers.strict_maximum_fiber μ (atFin m) _
    (measurable_localRecord m j)]
  have hm := CoordinateFibers.strict_maximum_fiber μ (atFin m) Set.univ MeasurableSet.univ
  simp only [Set.univ_inter,Set.preimage_univ,Measure.pi_univ,Measure.restrict_apply_univ,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hm
  rw [hm,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro z
  rw [local_record_fiber_measure μ m z hp hpj hpn,mul_comm]

end CyclicWindowCount

