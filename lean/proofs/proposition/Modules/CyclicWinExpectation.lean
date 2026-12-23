import WindowBridge

/- The finite probability identity uses WindowBridge and Mathlib's finite product
   measure invariance and indicator integrals. -/

namespace CyclicWindowCount

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {n p : ℕ} [NeZero n]

/-- The product-measure event that the cut j wins. -/
def winEvent (p : ℕ) (j : ZMod n) : Set (Fin n → ℝ) :=
  {x | Wins p (windowScore p x) j}

theorem measurable_windowScore (p : ℕ) (i : ZMod n) :
    Measurable (fun x : Fin n → ℝ => windowScore p x i) := by
  unfold windowScore
  fun_prop

theorem measurable_winEvent (p : ℕ) (j : ZMod n) : MeasurableSet (winEvent p j) := by
  have h : winEvent p j = ⋂ (i : ZMod n) (_ : i ≠ j) (_ : ¬Discarded p j i),
      {x | windowScore p x i < windowScore p x j} := by
    ext x
    simp [winEvent,Wins]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_windowScore p i) (measurable_windowScore p j)

private def valEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun i := ⟨i.val, ZMod.val_lt i⟩
  invFun i := (i.val : ZMod n)
  left_inv i := ZMod.natCast_zmod_val i
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private def addEquiv (k : ZMod n) : Equiv.Perm (ZMod n) where
  toFun i := i+k
  invFun i := i-k
  left_inv i := add_sub_cancel_right i k
  right_inv i := sub_add_cancel i k

private def rotateEquiv (k : ZMod n) : Equiv.Perm (Fin n) :=
  ((valEquiv n).symm.trans (addEquiv k)).trans (valEquiv n)

private theorem score_rotated (k i : ZMod n) (x : Fin n → ℝ) :
    windowScore p (x ∘ rotateEquiv k) i = windowScore p x (i+k) := by
  apply Finset.sum_congr rfl
  intro d _
  have he : i-(d : ZMod n)+k = i+k-(d : ZMod n) := by ring
  change x (rotateEquiv k (valEquiv n (i-(d : ZMod n)))) =
    x ((valEquiv n) (i+k-(d : ZMod n)))
  simp only [rotateEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, addEquiv]
  change x ((valEquiv n) ((i-(d : ZMod n))+k)) =
    x ((valEquiv n) (i+k-(d : ZMod n)))
  rw [he]

private theorem wins_rotated (k j : ZMod n) (x : Fin n → ℝ) :
    Wins p (windowScore p (x ∘ rotateEquiv k)) j ↔ Wins p (windowScore p x) (j+k) := by
  have hd (i : ZMod n) : Discarded p (j+k) (i+k) ↔ Discarded p j i := by
    unfold Discarded
    rw [show i+k-(j+k) = i-j by ring]
  constructor
  · intro h l hne hkeep
    let i := l-k
    have he : i+k = l := sub_add_cancel _ _
    have hne' : i ≠ j := fun hh => hne (he ▸ (congrArg (·+k) hh))
    have hkeep' : ¬Discarded p j i := fun hh => hkeep (he ▸ (hd i).mpr hh)
    simpa only [score_rotated, he] using h i hne' hkeep'
  · intro h i hne hkeep
    simp only [score_rotated]
    exact h (i+k) (fun he => hne (add_right_cancel he)) (fun he => hkeep ((hd i).mp he))

theorem measure_winEvent_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (j k : ZMod n) :
    (Measure.pi fun _ : Fin n => μ) (winEvent p j) =
    (Measure.pi fun _ : Fin n => μ) (winEvent p (j+k)) := by
  let e := rotateEquiv k
  have hm := measurePreserving_piCongrLeft (μ := fun _ : Fin n => μ) (f := e.symm)
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm :
      (Fin n → ℝ) → Fin n → ℝ) = fun x => x ∘ e := by
    funext x i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm x (e i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h
  have hpre : (fun x : Fin n → ℝ => x ∘ e) ⁻¹' winEvent p j = winEvent p (j+k) := by
    ext x
    exact wins_rotated k j x
  have h := hm.measure_preimage (measurable_winEvent p j).nullMeasurableSet
  rw [he, hpre] at h
  exact h.symm

private noncomputable def winIndicator (p : ℕ) (j : ZMod n) (x : Fin n → ℝ) : ℝ :=
  (winEvent p j).indicator (fun _ => 1) x

private theorem sum_winIndicator (x : Fin n → ℝ) :
    ∑ j : ZMod n, winIndicator p j x = (winCount p (windowScore p x) : ℝ) := by
  classical
  unfold winCount
  rw [Finset.card_filter]
  push_cast
  simp [winIndicator,winEvent,Set.indicator_apply]

/-- The expectation of the successful cut count equals n times any one cut probability. -/
theorem integral_winCount (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ZMod n) :
    (∫ x, (winCount p (windowScore p x) : ℝ) ∂(Measure.pi fun _ : Fin n => μ)) =
      (n : ℝ) * ((Measure.pi fun _ : Fin n => μ) (winEvent p j)).toReal := by
  let M := Measure.pi fun _ : Fin n => μ
  simp_rw [← sum_winIndicator]
  have hI (k : ZMod n) : Integrable (winIndicator p k) M :=
    (integrable_const 1).indicator (measurable_winEvent p k)
  rw [integral_finsetSum _ (fun k _ => hI k)]
  have hi (k : ZMod n) : (∫ x, winIndicator p k x ∂M) = (M (winEvent p k)).toReal := by
    simpa [winIndicator, measureReal_def] using
      integral_indicator_const (μ := M) (1 : ℝ) (measurable_winEvent p k)
  simp_rw [hi]
  have hsame (k : ZMod n) : M (winEvent p k) = M (winEvent p j) := by
    have he : k + (j-k) = j := by ring
    simpa only [he] using measure_winEvent_eq (p := p) μ k (j-k)
  simp_rw [hsame]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Expectation identity for the literal strict-window event in the frozen target. -/
theorem integral_winCount_eq_frozen (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : 0 < p) (hpn : p ≤ n) :
    (∫ x, (winCount p (windowScore p x) : ℝ) ∂(Measure.pi fun _ : Fin n => μ)) =
      (n : ℝ) * ((Measure.pi fun _ : Fin n => μ)
        {x | ∀ start : ℕ, start < n-p → lineScore p x start < lineScore p x (n-p)}).toReal := by
  rw [integral_winCount μ ((n-1 : ℕ) : ZMod n)]
  have h : winEvent p ((n-1 : ℕ) : ZMod n) =
      {x | ∀ start : ℕ, start < n-p → lineScore p x start < lineScore p x (n-p)} := by
    ext x
    exact (frozen_event_iff hp hpn x).symm
  rw [h]

end CyclicWindowCount

