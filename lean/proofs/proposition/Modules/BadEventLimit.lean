import GoodWindowCriterion
import BadSingleWindow
import LimitBridge

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CyclicWindowCount

open TailResidual

theorem badEvent_mass_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (n p : ℕ)
    (hμ : μ (Ioi 0) = 1) (hpn : p ≤ n+2) (b H : ℝ) :
    let M := Measure.pi fun _ : Fin (n+2) => μ
    (M (badEvent p)).toReal ≤ (M (Set.pi univ (fun _ => Iic b))).toReal +
      (M (smallMaxGap H)).toReal + (M (badCyclic p b H)).toReal := by
  let M := Measure.pi fun _ : Fin (n+2) => μ
  let A := Set.pi univ (fun _ : Fin (n+2) => Iic b)
  have ha : badEvent p ≤ᵐ[M] A ∪ smallMaxGap H ∪ badCyclic p b H := by
    filter_upwards [ae_positive_sample μ hμ (n+2)] with x hx hbad
    by_contra! hn
    have hnb : x ∉ badCyclic p b H := fun hp => hn (Or.inr hp)
    have hgap : x ∉ smallMaxGap H := fun hp => hn (Or.inl (Or.inr hp))
    have hbelow : x ∉ A := fun hp => hn (Or.inl (Or.inl hp))
    obtain ⟨m,hm,hfail⟩ := mem_iUnion.mp hbad
    apply hfail
    refine good_of_large_gap hpn x m b H (fun i => (hx i).le)
      (large_of_not_all_below x m hm b hbelow) (no_small_gap x m hm H hgap) ?_
    intro i hi
    by_contra! he
    apply hnb
    refine mem_iUnion.mpr ⟨i,hi,?_⟩
    exact he
  have hb := ENNReal.toReal_mono (measure_ne_top M _) (measure_mono_ae ha)
  exact hb.trans ((measure_union_toReal_le M (A ∪ smallMaxGap H) (badCyclic p b H)).trans
    (add_le_add_left (measure_union_toReal_le M A (smallMaxGap H)) _))

theorem allBelow_quantile_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (K b : ℝ) (hK : K ≤ (n:ℝ)) (hb : (TailResidual.tail μ b).toReal = K/(n:ℝ)) :
    ((Measure.pi fun _ : Fin n => μ) (Set.pi univ (fun _ => Iic b))).toReal ≤ Real.exp (-K) := by
  rw [tail_bound_interval, hb]
  exact Real.one_sub_div_pow_le_exp_neg hK

end CyclicWindowCount

