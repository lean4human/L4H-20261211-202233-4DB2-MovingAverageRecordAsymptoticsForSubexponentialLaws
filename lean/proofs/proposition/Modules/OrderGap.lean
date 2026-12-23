import GapTail

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace TailResidual

noncomputable def maximumValue {n : ℕ} (y : Fin (n+1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty y

theorem measurable_maximumValue {n : ℕ} : Measurable (maximumValue (n := n)) := by
  unfold maximumValue
  convert Finset.measurable_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty) (f := fun (i : Fin (n+1)) (x : Fin (n+1) → ℝ) => x i) (fun i _ => measurable_pi_apply i) using 1
  funext x
  rw [Finset.sup'_apply]

theorem le_maximumValue {n : ℕ} (y : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    y j ≤ maximumValue y :=
  Finset.le_sup' _ (Finset.mem_univ j)

theorem maximumValue_lt {n : ℕ} (y : Fin (n+1) → ℝ) (z : ℝ) :
    maximumValue y < z ↔ ∀ j, y j < z := by
  unfold maximumValue
  rw [Finset.sup'_lt_iff]
  simp

theorem maximumValue_ge {n : ℕ} (y : Fin (n+1) → ℝ) (z : ℝ) :
    z ≤ maximumValue y ↔ ∃ j, z ≤ y j := by
  rw [← not_lt,maximumValue_lt,not_forall]
  exact exists_congr fun _ => not_lt

theorem pair_gap_event_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n : ℕ} (i : Fin (n+2)) (H L ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ s ≥ L, (μ (Ioc s (s+H))).toReal ≤ ε*(tail μ s).toReal) :
    let M := Measure.pi fun _ : Fin (n+2) => μ
    let good := {x : Fin (n+2) → ℝ |
      ∀ j, j ≠ i → x j < x i}
    let bad := {x : Fin (n+2) → ℝ |
      (∀ j, j ≠ i → x j < x i) ∧
      L ≤ maximumValue (fun j => x (i.succAbove j)) ∧
      x i ≤ maximumValue (fun j => x (i.succAbove j)) + H}
    (M bad).toReal ≤ ε*(M good).toReal := by
  let M := Measure.pi fun _ : Fin (n+2) => μ
  let V := Measure.pi fun _ : Fin (n+1) => μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  let H₁ : Set (ℝ × (Fin (n+1) → ℝ)) := {z | maximumValue z.2 < z.1}
  let H₂ : Set (ℝ × (Fin (n+1) → ℝ)) := {z |
    maximumValue z.2 < z.1 ∧ L ≤ maximumValue z.2 ∧ z.1 ≤ maximumValue z.2+H}
  have h1 : MeasurableSet H₁ := measurableSet_lt (measurable_maximumValue.comp measurable_snd) measurable_fst
  have h2 : MeasurableSet H₂ := h1.inter ((measurableSet_le measurable_const
    (measurable_maximumValue.comp measurable_snd)).inter (measurableSet_le measurable_fst
      ((measurable_maximumValue.comp measurable_snd).add measurable_const)))
  have hm1 : e ⁻¹' H₁ = {x : Fin (n+2) → ℝ | ∀ j, j ≠ i → x j < x i} := by
    ext x
    change maximumValue (fun j => x (i.succAbove j)) < x i ↔ _
    rw [maximumValue_lt]
    constructor
    · intro hx j hj
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hj
      simpa [hk] using hx k
    · intro hx j
      exact hx _ (Fin.succAbove_ne i j)
  have hm2 : e ⁻¹' H₂ = {x : Fin (n+2) → ℝ |
      (∀ j, j ≠ i → x j < x i) ∧
      L ≤ maximumValue (fun j => x (i.succAbove j)) ∧
      x i ≤ maximumValue (fun j => x (i.succAbove j)) + H} := by
    ext x
    change (maximumValue (fun j => x (i.succAbove j)) < x i ∧ _ ∧ _) ↔ _
    have he := Set.ext_iff.mp hm1 x
    change maximumValue (fun j => x (i.succAbove j)) < x i ↔ _ at he
    exact and_congr_left' he
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) i
  change (M _).toReal ≤ ε*(M _).toReal
  rw [← hm2,← hm1,hmp.measure_preimage h2.nullMeasurableSet,hmp.measure_preimage h1.nullMeasurableSet,
    Measure.prod_apply_symm h2,Measure.prod_apply_symm h1]
  have hle :
      (∫⁻ y : Fin (n+1) → ℝ, μ ((fun z => (z,y)) ⁻¹' H₂) ∂V) ≤
        ENNReal.ofReal ε * (∫⁻ y : Fin (n+1) → ℝ, μ ((fun z => (z,y)) ⁻¹' H₁) ∂V) := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro y
    change μ ((fun z : ℝ => (z,y)) ⁻¹' H₂) ≤ ENNReal.ofReal ε * μ ((fun z : ℝ => (z,y)) ⁻¹' H₁)
    by_cases hy : L ≤ maximumValue y
    · have he1 : (fun z : ℝ => (z,y)) ⁻¹' H₁ = Ioi (maximumValue y) := by ext z; rfl
      have he2 : (fun z : ℝ => (z,y)) ⁻¹' H₂ = Ioc (maximumValue y) (maximumValue y+H) := by
        ext z
        simp [H₂,hy]
      rw [he1,he2]
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε]
      exact h _ hy
    · have he : (fun z : ℝ => (z,y)) ⁻¹' H₂ = ∅ := by ext z; simp [H₂,hy]
      rw [he,measure_empty]
      exact zero_le
  have hfin : (∫⁻ y : Fin (n+1) → ℝ, μ ((fun z => (z,y)) ⁻¹' H₁) ∂V) ≠ ⊤ := by
    rw [← Measure.prod_apply_symm h1]
    exact measure_ne_top _ _
  have hb := ENNReal.toReal_mono (by finiteness) hle
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hε] at hb

end TailResidual
