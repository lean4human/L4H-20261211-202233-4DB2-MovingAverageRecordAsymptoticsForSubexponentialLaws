import CycleSignProbability

namespace SparreAndersen

open Equiv Equiv.Perm
open MeasureTheory Set
open scoped BigOperators ENNReal

/-- The probability of all nonempty positive prefix sums, in the natural order. -/
def survivalEvent (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ k : ℕ, 0 < k → k ≤ n →
    0 < ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), x j}

private theorem sum_take_eq {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    ((((SparreAndersenAverage.permWord (1 : Perm (Fin n))).val).take k).map x).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), x j := by
  classical
  let l := ((SparreAndersenAverage.permWord (1 : Perm (Fin n))).val).take k
  have hnd : l.Nodup := ((SparreAndersenAverage.permWord (1 : Perm (Fin n))).prop.1).sublist
    (List.take_sublist _ _)
  have hset : l.toFinset = Finset.univ.filter (fun j : Fin n => j.val < k) := by
    ext j
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hj
      obtain ⟨i,hi,hij⟩ := List.mem_iff_getElem.mp hj
      have hlen : l.length = k := by simp [l,SparreAndersenAverage.permWord,hk]
      have hi' : i < k := by omega
      have he : j.val = i := by
        have hi'' : i < (List.take k (List.ofFn (id : Fin n → Fin n))).length := by
          simp [hk,hi']
        have hh : (List.take k (List.ofFn (id : Fin n → Fin n))).get ⟨i,hi''⟩ = j := hij
        simp only [List.get_eq_getElem,List.getElem_take,List.getElem_ofFn,id_def] at hh
        exact (congrArg Fin.val hh).symm
      omega
    · intro hj
      apply List.mem_iff_getElem.mpr
      have hi : j.val < l.length := by simpa [l,SparreAndersenAverage.permWord,hk] using hj
      refine ⟨j.val,hi,?_⟩
      have hi' : j.val < (List.take k (List.ofFn (id : Fin n → Fin n))).length := by
        simp [hk,hj]
      change (List.take k (List.ofFn (id : Fin n → Fin n))).get ⟨j.val,hi'⟩ = j
      simp only [List.get_eq_getElem,List.getElem_take,List.getElem_ofFn,id_def]
  have h (l : List (Fin n)) (hn : l.Nodup) : (l.map x).sum = ∑ j ∈ l.toFinset, x j := by
    induction l with
    | nil => simp
    | cons a as ih =>
      obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
      rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using ha),ih ht]
  rw [← hset]
  exact h l hnd

private theorem survivalEvent_eq_word (n : ℕ) :
    survivalEvent n = {x | BlockCycles.PositiveWord x (SparreAndersenAverage.permWord (1 : Perm (Fin n))).val} := by
  ext x
  unfold survivalEvent BlockCycles.PositiveWord
  have hlen : (SparreAndersenAverage.permWord (1 : Perm (Fin n))).val.length = n := by
    simp [SparreAndersenAverage.permWord]
  simp only [mem_ofPred_eq,hlen]
  constructor <;> intro h k hk hkn
  · rw [sum_take_eq x hkn]
    exact h k hk hkn
  · have hh := h k hk hkn
    rwa [sum_take_eq x hkn] at hh

/-- The finite Sparre Andersen theorem for iid atomless symmetric real increments.
The empty walk has survival probability one, and for n steps the probability is
the central binomial coefficient divided by 4^n. -/
theorem survival_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsym : Measure.map (fun x : ℝ => -x) μ = μ) (n : ℕ) :
    ((Measure.pi fun _ : Fin n => μ) (survivalEvent n)).toReal =
      (n.centralBinom : ℝ) / (4 : ℝ)^n := by
  cases n with
  | zero =>
    have h : survivalEvent 0 = Set.univ := by
      ext x
      simp [survivalEvent]
      omega
    simp [h]
  | succ n =>
    rw [survivalEvent_eq_word]
    have h := SparreAndersenAverage.average_positiveCycles (n := n) μ
    simp_rw [CycleSignProbability.positiveCycles_measure μ hsym] at h
    change ((n+1).factorial:ℝ) * _ = CyclePolynomial.polynomial (1/2) (n+1) at h
    have hn : ((n+1).factorial:ℝ) ≠ 0 := by positivity
    have he := (eq_div_iff hn).mpr ((mul_comm _ _).trans h)
    rw [he,CyclePolynomial.half_normalized]

end SparreAndersen
