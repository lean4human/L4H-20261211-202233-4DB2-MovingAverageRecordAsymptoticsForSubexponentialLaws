import WindowResidual
import WindowTieNull
import HeavyWindow
import PairDifferences

namespace CyclicWindowCount

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- A single window exceeds b with more than H mass outside its largest constituent. -/
def badSample (p : ℕ) (b H : ℝ) : Set (Fin p → ℝ) :=
  {x | b < ∑ j, x j ∧ ∀ j, (∀ k, x k ≤ x j) → H < (∑ k, x k)-x j}

private theorem measurable_badSample (p : ℕ) (b H : ℝ) :
    MeasurableSet (badSample p b H) := by
  have hsum : Measurable (fun x : Fin p → ℝ => ∑ j, x j) := by fun_prop
  have he : badSample p b H = {x : Fin p → ℝ | b < ∑ j, x j} ∩
      ⋂ j : Fin p, ((⋂ k : Fin p, {x : Fin p → ℝ | x k ≤ x j})ᶜ ∪
        {x : Fin p → ℝ | H < (∑ k, x k)-x j}) := by
    ext x
    simp [badSample, imp_iff_not_or]
  rw [he]
  exact (measurableSet_lt measurable_const hsum).inter (MeasurableSet.iInter fun j =>
    (MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k)
      (measurable_pi_apply j)).compl.union (measurableSet_lt measurable_const (hsum.sub (measurable_pi_apply j))))

/-- A particular large coordinate and a large sum over all other coordinates. -/
def largeWithRemainder {p : ℕ} (j : Fin (p+1)) (b H : ℝ) : Set (Fin (p+1) → ℝ) :=
  {x | b < x j ∧ H < ∑ k : Fin p, x (j.succAbove k)}

private theorem remainder_sum {p : ℕ} (j : Fin (p+1)) (x : Fin (p+1) → ℝ) :
    (∑ k ∈ Finset.univ.erase j, x k) = ∑ k : Fin p, x (j.succAbove k) := by
  have h₁ := Finset.sum_erase_add Finset.univ x (Finset.mem_univ j)
  have h₂ := j.sum_univ_succAbove x
  linarith

private theorem largeWithRemainder_measure {p : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (j : Fin (p+1)) (b H : ℝ) :
    (Measure.pi fun _ : Fin (p+1) => μ) (largeWithRemainder j b H) =
      μ (Ioi b) * (Measure.pi fun _ : Fin p => μ) (TailResidual.sumExceed H) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p+1) => ℝ) j
  have hs : MeasurableSet (TailResidual.sumExceed (p := p) H) :=
    measurableSet_lt measurable_const (by fun_prop)
  have he : largeWithRemainder j b H =
      e ⁻¹' (Ioi b ×ˢ TailResidual.sumExceed (p := p) H) := rfl
  rw [he,(measurePreserving_piFinSuccAbove (fun _ : Fin (p+1) => μ) j).measure_preimage
    ((measurableSet_Ioi.prod hs).nullMeasurableSet), Measure.prod_prod]

/-- Residual-or-big-coordinate bound for one iid window. -/
theorem badSample_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℕ) (b H : ℝ) :
    ((Measure.pi fun _ : Fin (p+1) => μ) (badSample (p+1) b H)).toReal ≤
      ((Measure.pi fun _ : Fin (p+1) => μ) (TailResidual.windowResidual b)).toReal +
      (p+1:ℝ) * (μ (Ioi b)).toReal *
        ((Measure.pi fun _ : Fin p => μ) (TailResidual.sumExceed H)).toReal := by
  let M := Measure.pi fun _ : Fin (p+1) => μ
  have hs : badSample (p+1) b H ⊆
      TailResidual.windowResidual b ∪ ⋃ j : Fin (p+1), largeWithRemainder j b H := by
    intro x hx
    rcases HeavyWindow.bad_window_cases x Finset.univ b H Finset.univ_nonempty hx.1
        (fun j _ hj => hx.2 j (fun i => hj i (Finset.mem_univ _))) with h | ⟨j,_,hj,hr⟩
    · refine Or.inl ⟨h.1,?_⟩
      rintro ⟨j,hj⟩
      exact (not_lt_of_ge (h.2 j (Finset.mem_univ _))) hj
    · exact Or.inr (mem_iUnion.mpr ⟨j,hj,by rwa [remainder_sum] at hr⟩)
  have hb : M (badSample (p+1) b H) ≤
      M (TailResidual.windowResidual b) + ∑ j : Fin (p+1), M (largeWithRemainder j b H) := by
    calc
      _ ≤ M (TailResidual.windowResidual b ∪ ⋃ j : Fin (p+1), largeWithRemainder j b H) := measure_mono hs
      _ ≤ M (TailResidual.windowResidual b) + M (⋃ j : Fin (p+1), largeWithRemainder j b H) := measure_union_le _ _
      _ ≤ _ := by
        apply add_le_add_right
        simpa only [tsum_fintype] using measure_iUnion_le (μ := M) (fun j => largeWithRemainder j b H)
  have hf : (∑ j : Fin (p+1), M (largeWithRemainder j b H)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,hf⟩) hb
  rw [ENNReal.toReal_add (measure_ne_top _ _) hf,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at h
  simp only [M,largeWithRemainder_measure,ENNReal.toReal_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  simpa only [Nat.cast_succ,mul_assoc] using h

variable {n : ℕ} [NeZero n]

/-- A cyclic window with a bad excess over its maximum constituent. -/
def badCyclicAt (p : ℕ) (b H : ℝ) (i : ZMod n) : Set (Fin n → ℝ) :=
  {x | b < windowScore p x i ∧ ∀ j ∈ windowVertices p i,
    (∀ k ∈ windowVertices p i, x k ≤ x j) → H < windowScore p x i - x j}

def badCyclic (p : ℕ) (b H : ℝ) : Set (Fin n → ℝ) :=
  ⋃ i : ZMod n, badCyclicAt p b H i

/-- The p positions of a cyclic window form an embedding of a length-p vector. -/
def windowEmbedding {p : ℕ} (hpn : p ≤ n) (i : ZMod n) : Fin p ↪ Fin n where
  toFun j := ⟨(i-(j.val:ZMod n)).val,ZMod.val_lt _⟩
  inj' := by
    intro j k he
    have h := ZMod.val_injective n (congrArg Fin.val he)
    have h' : (j.val : ZMod n) = (k.val : ZMod n) := sub_right_inj.mp h
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le hpn),
      ZMod.val_natCast_of_lt (k.isLt.trans_le hpn)] at hv
    exact Fin.ext hv

private theorem mem_windowVertices_iff {p : ℕ} (hpn : p ≤ n) (i : ZMod n) (j : Fin n) :
    j ∈ windowVertices p i ↔ ∃ k, windowEmbedding hpn i k = j := by
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    exact ⟨⟨d,Finset.mem_range.mp hd⟩,he⟩
  · rintro ⟨k,rfl⟩
    exact Finset.mem_image.mpr ⟨k.val,Finset.mem_range.mpr k.isLt,rfl⟩

theorem badCyclicAt_eq_preimage {p : ℕ} (hpn : p ≤ n) (b H : ℝ) (i : ZMod n) :
    badCyclicAt p b H i = (fun x : Fin n → ℝ => x ∘ windowEmbedding hpn i) ⁻¹' badSample p b H := by
  ext x
  have hs : windowScore p x i = ∑ j : Fin p, x (windowEmbedding hpn i j) := by
    unfold windowScore
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  change (b < windowScore p x i ∧ ∀ j ∈ windowVertices p i, (∀ k ∈ windowVertices p i, x k ≤ x j) →
      H < windowScore p x i-x j) ↔ _
  rw [hs]
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb,fun j hj => h _ ((mem_windowVertices_iff hpn i _).mpr ⟨j,rfl⟩) ?_⟩
    intro k hk
    obtain ⟨l,rfl⟩ := (mem_windowVertices_iff hpn i _).mp hk
    exact hj l
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_⟩
    intro j hj hmax
    obtain ⟨l,rfl⟩ := (mem_windowVertices_iff hpn i _).mp hj
    exact h l (fun k => hmax _ ((mem_windowVertices_iff hpn i _).mpr ⟨k,rfl⟩))

/-- Union bound over all n cyclic windows. No independence of the overlapping
windows is used. -/
theorem badCyclic_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℕ) (hpn : p+1 ≤ n)
    (b H : ℝ) :
    ((Measure.pi fun _ : Fin n => μ) (badCyclic (p+1) b H)).toReal ≤
      (n : ℝ) * (((Measure.pi fun _ : Fin (p+1) => μ) (TailResidual.windowResidual b)).toReal +
        (p+1:ℝ) * (μ (Ioi b)).toReal *
          ((Measure.pi fun _ : Fin p => μ) (TailResidual.sumExceed H)).toReal) := by
  let M := Measure.pi fun _ : Fin n => μ
  have he (i : ZMod n) : M (badCyclicAt (p+1) b H i) =
      (Measure.pi fun _ : Fin (p+1) => μ) (badSample (p+1) b H) := by
    rw [badCyclicAt_eq_preimage hpn,
      (PairDifferences.select_product μ (windowEmbedding hpn i)).measure_preimage
        (measurable_badSample _ _ _).nullMeasurableSet]
  have hb := measure_iUnion_le (μ := M) (fun i : ZMod n => badCyclicAt (p+1) b H i)
  rw [tsum_fintype] at hb
  have hf : (∑ i : ZMod n, M (badCyclicAt (p+1) b H i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)
  have h := ENNReal.toReal_mono hf hb
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] at h
  simp_rw [he] at h
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (badSample_bound μ p b H) (by positivity))

end CyclicWindowCount

