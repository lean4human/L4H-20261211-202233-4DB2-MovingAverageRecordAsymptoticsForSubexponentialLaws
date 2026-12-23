import CyclicWinExpectation
import WindowTieNull
import HeavyWindow

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace CyclicWindowCount

variable {n p : ℕ} [NeZero n]

noncomputable def leader (x : Fin n → ℝ) : ZMod n := by
  classical
  exact if h : ∃ m : ZMod n, ∀ i : ZMod n, x ⟨i.val, ZMod.val_lt _⟩ ≤ x ⟨m.val, ZMod.val_lt _⟩ then
    Classical.choose h else 0

-- The count and local identity permit any specified maximizing center; the
-- remaining step makes the largest-index selector measurable.
theorem exists_leader (x : Fin n → ℝ) :
    ∃ m : ZMod n, ∀ i : ZMod n, x ⟨i.val, ZMod.val_lt _⟩ ≤ x ⟨m.val, ZMod.val_lt _⟩ := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun i : ZMod n => x ⟨i.val, ZMod.val_lt _⟩) Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

theorem leader_max (x : Fin n → ℝ) (i : ZMod n) :
    x ⟨i.val, ZMod.val_lt _⟩ ≤ x ⟨(leader x).val, ZMod.val_lt _⟩ := by
  classical
  unfold leader
  rw [dite_eq_left (exists_leader x)]
  exact Classical.choose_spec (exists_leader x) i

theorem leader_eq_of_strict (x : Fin n → ℝ) (m : ZMod n)
    (hm : ∀ i : ZMod n, i ≠ m → x ⟨i.val, ZMod.val_lt _⟩ < x ⟨m.val, ZMod.val_lt _⟩) :
    leader x = m := by
  by_contra h
  exact (not_lt_of_ge (leader_max x m)) (hm _ h)

def strictLeader (m : ZMod n) : Set (Fin n → ℝ) :=
  {x | ∀ i : ZMod n, i ≠ m → x ⟨i.val, ZMod.val_lt _⟩ < x ⟨m.val, ZMod.val_lt _⟩}

theorem measurable_strictLeader (m : ZMod n) : MeasurableSet (strictLeader m) := by
  simp only [strictLeader, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

theorem measurable_goodFor (p : ℕ) (m : ZMod n) :
    MeasurableSet {x : Fin n → ℝ | Good p (windowScore p x) m} := by
  simp only [Good, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_windowScore p j) (measurable_windowScore p i)

noncomputable def localAggregate (p : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ m : ZMod n, (strictLeader m).indicator
    (fun y => (localCount p (windowScore p y) m : ℝ)) x

def badEvent (p : ℕ) : Set (Fin n → ℝ) :=
  ⋃ m : ZMod n, strictLeader m ∩ {x | ¬ Good p (windowScore p x) m}

theorem measurable_badEvent (p : ℕ) : MeasurableSet (badEvent (n := n) p) := by
  unfold badEvent
  exact MeasurableSet.iUnion fun m =>
    (measurable_strictLeader m).inter (measurable_goodFor p m).compl

theorem localAggregate_eq {x : Fin n → ℝ} {m : ZMod n} (hm : x ∈ strictLeader m) :
    localAggregate p x = localCount p (windowScore p x) m := by
  classical
  unfold localAggregate
  rw [Finset.sum_eq_single m]
  · simp [Set.indicator_of_mem hm]
  · intro j _ hj
    have hnot : x ∉ strictLeader j := by
      intro h
      exact lt_asymm (hm j hj) (h m hj.symm)
    simp [Set.indicator_of_notMem hnot]
  · simp

theorem badEvent_iff {x : Fin n → ℝ} {m : ZMod n} (hm : x ∈ strictLeader m) :
    x ∈ badEvent p ↔ ¬ Good p (windowScore p x) m := by
  simp only [badEvent,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
  constructor
  · rintro ⟨j,hj,hbad⟩
    have hsame : j = m := by
      by_contra h
      exact lt_asymm (hm j h) (hj m (Ne.symm h))
    rwa [hsame] at hbad
  · intro h
    exact ⟨m,hm,h⟩

theorem ae_strictLeader_exists (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∃ m : ZMod n, x ∈ strictLeader m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  filter_upwards [CoordinateFibers.ae_exists_strict_maximum (n := k) μ] with x hx
  obtain ⟨i,hi⟩ := hx
  refine ⟨(i.val : ZMod (k+1)),?_⟩
  intro j hj
  have hv : ((i.val : ZMod (k+1))).val = i.val :=
    ZMod.val_natCast_of_lt i.isLt
  have hj' : (⟨j.val,ZMod.val_lt j⟩ : Fin (k+1)) ≠ i := by
    intro h
    apply hj
    apply ZMod.val_injective (k+1)
    rw [hv]
    exact congrArg Fin.val h
  simpa only [hv] using hi.1 _ hj'

theorem ae_error_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hp : 0 < p) (hpn : 2*p-1 ≤ n) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ),
      |(winCount p (windowScore p x) : ℝ) - localAggregate p x| ≤
        (badEvent p).indicator (fun _ => (p:ℝ)) x := by
  classical
  filter_upwards [ae_windowScore_injective μ hp hpn,ae_strictLeader_exists (n := n) μ]
    with x hx hm
  obtain ⟨m,hm⟩ := hm
  rw [localAggregate_eq hm]
  have h := count_error_bound hp hpn (windowScore p x) hx m
  by_cases hg : Good p (windowScore p x) m
  · have hnot : x ∉ badEvent p := fun h => (badEvent_iff hm).mp h hg
    simpa [hnot,hg,Set.indicator_apply] using h
  · have hyes : x ∈ badEvent p := (badEvent_iff hm).mpr hg
    simpa [hyes,hg,Set.indicator_apply] using h

theorem measurable_localRecord (m : ZMod n) (j : ℕ) :
    MeasurableSet {x : Fin n → ℝ | LocalRecord (windowScore p x) m j} := by
  simp only [LocalRecord, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_windowScore p _) (measurable_windowScore p _)

theorem localCount_eq_sum (x : Fin n → ℝ) (m : ZMod n) :
    (localCount p (windowScore p x) m : ℝ) =
    ∑ j ∈ Finset.range p, ({y : Fin n → ℝ | LocalRecord (windowScore p y) m j}).indicator
      (fun _ => (1:ℝ)) x := by
  classical
  unfold localCount
  rw [Finset.card_filter]
  push_cast
  simp [Set.indicator_apply]

theorem integrable_localCount (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ZMod n) :
    Integrable (fun x : Fin n → ℝ => (localCount p (windowScore p x) m : ℝ))
      (Measure.pi fun _ : Fin n => μ) := by
  simp_rw [localCount_eq_sum]
  exact integrable_finsetSum _ fun j _ =>
    (integrable_const 1).indicator (measurable_localRecord m j)

theorem integrable_localAggregate (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (localAggregate (n := n) p) (Measure.pi fun _ : Fin n => μ) := by
  unfold localAggregate
  exact integrable_finsetSum _ fun m _ =>
    (integrable_localCount μ m).indicator (measurable_strictLeader m)

theorem integrable_winCount (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x : Fin n → ℝ => (winCount p (windowScore p x) : ℝ))
      (Measure.pi fun _ : Fin n => μ) := by
  classical
  have he (x : Fin n → ℝ) : (winCount p (windowScore p x) : ℝ) =
    ∑ j : ZMod n, (winEvent p j).indicator (fun _ => (1:ℝ)) x := by
    unfold winCount
    rw [Finset.card_filter]
    push_cast
    simp [Set.indicator_apply,winEvent]
  simp_rw [he]
  exact integrable_finsetSum _ fun j _ => (integrable_const 1).indicator (measurable_winEvent p j)

theorem mean_error_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hp : 0 < p) (hpn : 2*p-1 ≤ n) :
    let M := Measure.pi fun _ : Fin n => μ
    |(∫ x, (winCount p (windowScore p x) : ℝ) ∂M) -
      (∫ x, localAggregate p x ∂M)| ≤ (p:ℝ)*(M (badEvent p)).toReal := by
  let M := Measure.pi fun _ : Fin n => μ
  have hW := integrable_winCount (p := p) (n := n) μ
  have hB := integrable_localAggregate (p := p) (n := n) μ
  have hE : Integrable (fun x : Fin n → ℝ =>
      (winCount p (windowScore p x) : ℝ) - localAggregate p x) M := hW.sub hB
  have hbad : Integrable ((badEvent p : Set (Fin n → ℝ)).indicator (fun _ => (p:ℝ))) M :=
    (integrable_const _).indicator (measurable_badEvent p)
  change |(∫ x, (winCount p (windowScore p x) : ℝ) ∂M) -
      (∫ x, localAggregate p x ∂M)| ≤ (p:ℝ)*(M (badEvent p)).toReal
  rw [← integral_sub hW hB]
  calc
    _ ≤ ∫ x, |(winCount p (windowScore p x) : ℝ) - localAggregate p x| ∂M := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := M) (fun x : Fin n → ℝ => (winCount p (windowScore p x) : ℝ) - localAggregate p x)
    _ ≤ ∫ x, (badEvent p).indicator (fun _ => (p:ℝ)) x ∂M :=
      integral_mono_ae hE.abs hbad (ae_error_bound μ hp hpn)
    _ = _ := by rw [integral_indicator_const _ (measurable_badEvent p)]; simp [measureReal_def,mul_comm]


end CyclicWindowCount


