import SparreAndersenAverage

namespace CycleSignProbability

open Equiv Equiv.Perm
open MeasureTheory Set
open scoped BigOperators ENNReal

variable {n : ℕ}

abbrev Cycles (σ : Perm (Fin n)) := Quotient (SameCycle.setoid σ)

private noncomputable instance (σ : Perm (Fin n)) : Fintype (Cycles σ) :=
  Fintype.ofFinite _

/-- Set of labels in a specified orbit of a permutation. -/
noncomputable def orbit (σ : Perm (Fin n)) (q : Cycles σ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => Quotient.mk (SameCycle.setoid σ) i = q)

noncomputable def cycleSum (σ : Perm (Fin n)) (q : Cycles σ) (x : Fin n → ℝ) : ℝ :=
  ∑ i ∈ orbit σ q, x i

private theorem mem_orbit (σ : Perm (Fin n)) (q : Cycles σ) (i : Fin n) :
    i ∈ orbit σ q ↔ Quotient.mk (SameCycle.setoid σ) i = q := by
  classical
  simp [orbit]

private theorem orbit_nonempty (σ : Perm (Fin n)) (q : Cycles σ) : (orbit σ q).Nonempty :=
  ⟨q.out,(mem_orbit σ q _).mpr (Quotient.out_eq q)⟩

private theorem cycleSum_measurable (σ : Perm (Fin n)) (q : Cycles σ) :
    Measurable (cycleSum σ q) := by
  unfold cycleSum
  fun_prop

private theorem cycleSum_null {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (σ : Perm (Fin (n+1))) (q : Cycles σ) :
    (Measure.pi fun _ : Fin (n+1) => μ) {x | cycleSum σ q x = 0} = 0 := by
  classical
  let c : Fin (n+1) → ℝ := fun i => if i ∈ orbit σ q then 1 else 0
  obtain ⟨i,hi⟩ := orbit_nonempty σ q
  have hz := GenericMeansAE.affine_null μ c i (by simp [c,hi]) 0
  have he : {x : Fin (n+1) → ℝ | cycleSum σ q x = 0} =
      {x | ∑ j, c j * x j = 0} := by
    ext x
    change cycleSum σ q x = 0 ↔ _
    unfold cycleSum c
    simp only [mem_ofPred_eq,ite_mul,one_mul,zero_mul]
    rw [← Finset.sum_filter]
    simp
  rw [he]
  exact hz

/-- All cycle sums have nonzero sign almost surely. -/
private theorem ae_cycleSum_ne {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (σ : Perm (Fin (n+1))) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (n+1) => μ), ∀ q, cycleSum σ q x ≠ 0 := by
  rw [ae_all_iff]
  intro q
  rw [ae_iff]
  simpa only [not_not] using cycleSum_null μ σ q

private theorem listSum_eq (σ : Perm (Fin n)) (i : Fin n) (x : Fin n → ℝ) :
    ((BlockCycles.cycleWord σ i).map x).sum =
      cycleSum σ (Quotient.mk (SameCycle.setoid σ) i) x := by
  classical
  have hs : (BlockCycles.cycleWord σ i).toFinset = orbit σ (Quotient.mk (SameCycle.setoid σ) i) := by
    ext j
    rw [List.mem_toFinset,BlockCycles.mem_cycleWord,mem_orbit]
    exact ⟨fun h => Quotient.sound h.symm,fun h => (Quotient.exact h : σ.SameCycle j i).symm⟩
  unfold cycleSum
  rw [← hs]
  have h (l : List (Fin n)) (hn : l.Nodup) : (l.map x).sum = ∑ j ∈ l.toFinset, x j := by
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using ha),ih ht]
  exact h _ (BlockCycles.cycleWord_nodup σ i)

private theorem positiveCycles_iff (σ : Perm (Fin n)) (x : Fin n → ℝ) :
    BlockCycles.PositiveCycles x σ ↔ ∀ q, 0 < cycleSum σ q x := by
  unfold BlockCycles.PositiveCycles
  simp only [listSum_eq]
  constructor
  · intro h q
    simpa only [Quotient.out_eq] using h q.out
  · intro h i
    exact h _

/-- A prescribed sign pattern for the orbit sums, with zero sums excluded. -/
def signEvent (σ : Perm (Fin n)) (s : Cycles σ → Bool) : Set (Fin n → ℝ) :=
  {x | ∀ q, if s q then 0 < cycleSum σ q x else cycleSum σ q x < 0}

private theorem measurable_signEvent (σ : Perm (Fin n)) (s : Cycles σ → Bool) :
    MeasurableSet (signEvent σ s) := by
  unfold signEvent
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  cases h : s q
  · exact measurableSet_lt (cycleSum_measurable σ q) measurable_const
  · exact measurableSet_lt measurable_const (cycleSum_measurable σ q)

private def flip (σ : Perm (Fin n)) (s : Cycles σ → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if s (Quotient.mk (SameCycle.setoid σ) i) then x i else -x i

private theorem flip_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : Measure.map (fun x : ℝ => -x) μ = μ)
    (σ : Perm (Fin n)) (s : Cycles σ → Bool) :
    MeasurePreserving (flip σ s) (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ) := by
  change MeasurePreserving (fun x : Fin n → ℝ => fun i =>
    (fun z : ℝ => if s (Quotient.mk (SameCycle.setoid σ) i) then z else -z) (x i))
    (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => μ)
  apply measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => μ)
    (f := fun i z => if s (Quotient.mk (SameCycle.setoid σ) i) then z else -z)
  intro i
  cases h : s (Quotient.mk (SameCycle.setoid σ) i)
  · simpa [h] using (show MeasurePreserving (fun x : ℝ => -x) μ μ from ⟨measurable_neg,hsym⟩)
  · simp only [eq_self, ite_true]
    exact MeasurePreserving.id μ

private theorem cycleSum_flip (σ : Perm (Fin n)) (s : Cycles σ → Bool) (q : Cycles σ)
    (x : Fin n → ℝ) :
    cycleSum σ q (flip σ s x) = if s q then cycleSum σ q x else -cycleSum σ q x := by
  unfold cycleSum
  by_cases h : s q = true
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro i hi
    unfold flip
    simp [(mem_orbit σ q i).mp hi,h]
  · have h' : s q = false := Bool.eq_false_of_not_eq_true h
    rw [ite_eq_right h,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold flip
    simp [(mem_orbit σ q i).mp hi,h']

private theorem signEvent_eq_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsym : Measure.map (fun x : ℝ => -x) μ = μ)
    (σ : Perm (Fin n)) (s : Cycles σ → Bool) :
    (Measure.pi fun _ : Fin n => μ) (signEvent σ s) =
    (Measure.pi fun _ : Fin n => μ) (signEvent σ (fun _ => true)) := by
  have he : flip σ s ⁻¹' signEvent σ (fun _ => true) = signEvent σ s := by
    ext x
    simp only [mem_preimage,signEvent,mem_ofPred_eq,ite_true,cycleSum_flip]
    constructor <;> intro h q <;> cases hs : s q <;> simpa [hs] using h q
  rw [← he]
  exact (flip_preserving μ hsym σ s).measure_preimage (measurable_signEvent σ _).nullMeasurableSet

/-- For symmetric atomless iid increments, every permutation's cycle sums are
positive with probability (2^{-c(sigma)}). -/
theorem positiveCycles_measure {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsym : Measure.map (fun x : ℝ => -x) μ = μ)
    (σ : Perm (Fin (n+1))) :
    ((Measure.pi fun _ : Fin (n+1) => μ) {x | BlockCycles.PositiveCycles x σ}).toReal =
      (1/2 : ℝ) ^ CyclePolynomial.count σ := by
  classical
  let M := Measure.pi fun _ : Fin (n+1) => μ
  have hmeas : ∀ s : Cycles σ → Bool, MeasurableSet (signEvent σ s) := measurable_signEvent σ
  have hdis : Pairwise (fun s t : Cycles σ → Bool => Disjoint (signEvent σ s) (signEvent σ t)) := by
    intro s t hst
    rw [Set.disjoint_left]
    intro x hs ht
    have he : s = t := by
      funext q
      have h₁ := hs q
      have h₂ := ht q
      cases hsq : s q <;> cases htq : t q <;> simp only [hsq,htq,ite_true,ite_false,Bool.false_eq_true] at *
      all_goals try linarith
    exact hst he
  have hU : M (⋃ s : Cycles σ → Bool, signEvent σ s) = 1 := by
    have ha : ∀ᵐ x ∂M, x ∈ ⋃ s : Cycles σ → Bool, signEvent σ s := by
      filter_upwards [ae_cycleSum_ne μ σ] with x hx
      let s : Cycles σ → Bool := fun q => decide (0 < cycleSum σ q x)
      refine mem_iUnion.mpr ⟨s,?_⟩
      intro q
      by_cases hp : 0 < cycleSum σ q x
      · simp [s,hp]
      · simp [s,hp,lt_of_le_of_ne (le_of_not_gt hp) (hx q)]
    have hzero : M (⋃ s : Cycles σ → Bool, signEvent σ s)ᶜ = 0 := ae_iff.mp ha
    have hcompl := measure_compl (μ := M) (MeasurableSet.iUnion hmeas) (measure_ne_top _ _)
    rw [hzero,measure_univ] at hcompl
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl.symm)
  have hsum : (∑ s : Cycles σ → Bool, M (signEvent σ s)) = 1 := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _),← MeasureTheory.measure_iUnion hdis hmeas]
    exact hU
  simp_rw [show ∀ s, M (signEvent σ s) = M (signEvent σ (fun _ => true)) from
    signEvent_eq_measure μ hsym σ] at hsum
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul] at hsum
  have hc : Fintype.card (Cycles σ) = CyclePolynomial.count σ := (Nat.card_eq_fintype_card).symm
  rw [hc] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at hreal
  have hset : {x | BlockCycles.PositiveCycles x σ} = signEvent σ (fun _ => true) := by
    ext x
    exact (positiveCycles_iff σ x).trans (by simp [signEvent])
  rw [hset]
  have hz : (2:ℝ)^CyclePolynomial.count σ ≠ 0 := by positivity
  push_cast at hreal
  rw [div_pow,one_pow]
  change (M (signEvent σ fun _ => true)).toReal = _
  apply (eq_div_iff hz).mpr
  exact (mul_comm _ _).trans hreal

end CycleSignProbability
