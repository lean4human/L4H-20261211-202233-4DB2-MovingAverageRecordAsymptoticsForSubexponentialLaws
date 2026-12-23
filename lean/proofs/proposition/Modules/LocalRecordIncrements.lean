import TopWindowError
import PairDifferences

namespace CyclicWindowCount

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {n p : ℕ} [NeZero n]

def atFin (i : ZMod n) : Fin n := ⟨i.val,ZMod.val_lt i⟩

private theorem atFin_injective : Function.Injective (atFin (n := n)) := by
  intro i j h
  exact ZMod.val_injective _ (congrArg Fin.val h)

private def reversedOffset {p j : ℕ} (hpj : j < p) (k : Fin j) : Fin (p-1) :=
  ⟨j-1-k.val,by have := k.isLt; omega⟩

private theorem reversedOffset_injective {p j : ℕ} (hpj : j < p) :
    Function.Injective (reversedOffset hpj) := by
  intro k l h
  have he := congrArg Fin.val h
  change j-1-k.val = j-1-l.val at he
  have hk := k.isLt
  have hl := l.isLt
  exact Fin.ext (by omega)

/-- The indices of the pairwise differences for the record at offset j, in reverse
order from j down to one. -/
def backwardsPairs (hpj : j < p) (hpn : 2*p-1 ≤ n) (m : ZMod n) :
    Fin j ⊕ Fin j ↪ Fin n where
  toFun s := atFin (neighbor p m (s.map (reversedOffset hpj) (reversedOffset hpj)))
  inj' := by
    intro s t he
    have h := neighbor_injective hpn m (atFin_injective he)
    cases s <;> cases t <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq] at h ⊢
    all_goals exact reversedOffset_injective hpj h

theorem backwardsPairs_ne_center (hpj : j < p) (hpn : 2*p-1 ≤ n) (m : ZMod n)
    (s : Fin j ⊕ Fin j) : backwardsPairs hpj hpn m s ≠ atFin m := by
  intro h
  exact neighbor_ne_center hpn m _ (atFin_injective h)

private def localScore (p : ℕ) (x : Fin n → ℝ) (m : ZMod n) (j : ℕ) : ℝ :=
  windowScore p x (m+(j : ZMod n))

private theorem backward_diff (x : Fin n → ℝ) (m : ZMod n)
    (hp : 0 < p) (hpj : j < p) (hpn : 2*p-1 ≤ n) (k : Fin j) :
    x (backwardsPairs hpj hpn m (.inl k)) - x (backwardsPairs hpj hpn m (.inr k)) =
      localScore p x m (j-k.val) - localScore p x m (j-1-k.val) := by
  have hk := k.isLt
  have he : j-1-k.val+1 = j-k.val := by omega
  have h := windowScore_succ_sub hp x (m + ((j-1-k.val : ℕ) : ZMod n))
  have hc : m+((j-1-k.val:ℕ):ZMod n)+1 = m+((j-1-k.val+1:ℕ):ZMod n) := by
    push_cast
    ring
  rw [hc] at h
  change x (atFin (m + ((j-1-k.val+1 : ℕ):ZMod n))) -
      x (atFin (m + ((j-1-k.val+1 : ℕ):ZMod n)-(p:ZMod n))) = _
  unfold atFin localScore
  rw [← h,he]

private theorem telescope (T : ℕ → ℝ) (j : ℕ) {k : ℕ} (hk : k ≤ j) :
    (∑ l ∈ Finset.range k, (T (j-l)-T (j-1-l))) = T j-T (j-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    rw [show j-1-k = j-(k+1) by omega]
    ring

private theorem sum_fin_lt {j k : ℕ} (hk : k ≤ j) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin j => i.val < k), f i.val) =
      ∑ i ∈ Finset.range k, f i := by
  let E : Fin j ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : (Finset.univ.filter (fun i : Fin j => i.val < k)).map E = Finset.range k := by
    ext i
    constructor
    · intro hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
    · intro hi
      have h := Finset.mem_range.mp hi
      exact Finset.mem_map.mpr ⟨⟨i,h.trans_le hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  rw [← he,Finset.sum_map]
  rfl

/-- A strict local record is precisely survival of the reversed increments. -/
theorem localRecord_iff_backward_survival (x : Fin n → ℝ) (m : ZMod n)
    (hp : 0 < p) (hpj : j < p) (hpn : 2*p-1 ≤ n) :
    LocalRecord (windowScore p x) m j ↔
      (fun k : Fin j => x (backwardsPairs hpj hpn m (.inl k)) - x (backwardsPairs hpj hpn m (.inr k))) ∈
        SparreAndersen.survivalEvent j := by
  change (∀ i < j, localScore p x m i < localScore p x m j) ↔ _
  unfold SparreAndersen.survivalEvent
  have hsum (k : ℕ) (hk : k ≤ j) :
      (∑ l ∈ Finset.univ.filter (fun l : Fin j => l.val < k),
        (x (backwardsPairs hpj hpn m (.inl l))-x (backwardsPairs hpj hpn m (.inr l)))) =
        localScore p x m j - localScore p x m (j-k) := by
    simp_rw [backward_diff x m hp hpj hpn]
    rw [sum_fin_lt hk (fun l => localScore p x m (j-l) - localScore p x m (j-1-l)),
      telescope _ _ hk]
  constructor
  · intro h k hk hkj
    rw [hsum k hkj]
    exact sub_pos.mpr (h (j-k) (by omega))
  · intro h i hi
    have he := h (j-i) (by omega) (by omega)
    rw [hsum (j-i) (by omega),show j-(j-i)=i by omega] at he
    exact sub_pos.mp he

end CyclicWindowCount

