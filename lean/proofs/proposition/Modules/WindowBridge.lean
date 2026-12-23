import CyclicWindowCount

namespace CyclicWindowCount

open scoped BigOperators

variable {n p : ℕ} [NeZero n]

/-- The score of the cyclic window ending at i, including its last vertex. -/
def windowScore (p : ℕ) (x : Fin n → ℝ) (i : ZMod n) : ℝ :=
  ∑ d ∈ Finset.range p, x ⟨(i - (d : ZMod n)).val, ZMod.val_lt _⟩

/-- The literal window sum from the frozen target. -/
def lineScore (p : ℕ) (x : Fin n → ℝ) (start : ℕ) : ℝ :=
  ∑ d ∈ Finset.range p, if h : start + d < n then x ⟨start+d,h⟩ else 0

omit [NeZero n] in
/-- The block consists of exactly those windows whose vertex set contains m. -/
theorem mem_block_iff_contains (m i : ZMod n) :
    i ∈ block p m ↔ ∃ d < p, i - (d : ZMod n) = m := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    refine ⟨d, Finset.mem_range.mp hd, ?_⟩
    ring
  · rintro ⟨d,hd,h⟩
    refine Finset.mem_image.mpr ⟨d,Finset.mem_range.mpr hd, ?_⟩
    linear_combination -h

/-- Distinct cyclic windows have an endpoint in exactly one window when n ≥ 2p−1. -/
theorem exclusive_endpoint (hpn : 2*p-1 ≤ n) (hp : 0 < p) {i j : ZMod n} (hij : i ≠ j) :
    i ∉ block p j ∨ j ∉ block p i := by
  by_contra! h
  have hp' : p ≤ n := by omega
  have hd := (mem_block_iff hp' j i).mp h.1
  have he := (mem_block_iff hp' i j).mp h.2
  have hdi : 0 < (i-j).val := by
    by_contra! hz
    exact hij (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by omega)))
  have hle : (i-j).val < n := ZMod.val_lt _
  have heq : j-i = ((n-(i-j).val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hle.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    ring
  rw [heq, ZMod.val_natCast_of_lt (by omega)] at he
  omega

/-- Each of the p−1 local increments uses one new right vertex and one old left vertex. -/
def neighbor (p : ℕ) (m : ZMod n) : Fin (p-1) ⊕ Fin (p-1) → ZMod n
  | Sum.inl j => m + ((j.val+1 : ℕ) : ZMod n)
  | Sum.inr j => m + ((j.val+1 : ℕ) : ZMod n) - (p : ZMod n)

omit [NeZero n] in
/-- The 2p−2 neighboring vertices used by the increments are all distinct. -/
theorem neighbor_injective (hpn : 2*p-1 ≤ n) (m : ZMod n) :
    Function.Injective (neighbor p m) := by
  have hleft (j : Fin (p-1)) : ((j.val+1 : ℕ) : ZMod n).val = j.val+1 :=
    ZMod.val_natCast_of_lt (by have := j.isLt; omega)
  have hright (j : Fin (p-1)) :
      (((j.val+1 : ℕ) : ZMod n) - (p : ZMod n)).val = n+j.val+1-p := by
    have hb := j.isLt
    have he : ((j.val+1 : ℕ) : ZMod n) - (p : ZMod n) =
        ((n+j.val+1-p : ℕ) : ZMod n) := by
      push_cast [Nat.cast_sub (by omega : p ≤ n+j.val+1)]
      rw [ZMod.natCast_self]
      ring
    rw [he,ZMod.val_natCast_of_lt (by omega)]
  intro a b he
  have hval := congrArg (fun z : ZMod n => (z-m).val) he
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      simp only [neighbor, add_sub_cancel_left, hleft] at hval
      exact congrArg Sum.inl (Fin.ext (by omega) : a = b)
    | inr b =>
      have hd : m + ((b.val+1 : ℕ) : ZMod n) - (p : ZMod n) - m =
          ((b.val+1 : ℕ) : ZMod n) - (p : ZMod n) := by ring
      simp only [neighbor, add_sub_cancel_left, hd, hleft, hright] at hval
      have ha := a.isLt
      have hb := b.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      have hd : m + ((a.val+1 : ℕ) : ZMod n) - (p : ZMod n) - m =
          ((a.val+1 : ℕ) : ZMod n) - (p : ZMod n) := by ring
      simp only [neighbor, add_sub_cancel_left, hd, hleft, hright] at hval
      have ha := a.isLt
      have hb := b.isLt
      omega
    | inr b =>
      have hd (s : Fin (p-1)) : m + ((s.val+1 : ℕ) : ZMod n) - (p : ZMod n) - m =
          ((s.val+1 : ℕ) : ZMod n) - (p : ZMod n) := by ring
      simp only [neighbor, hd, hright] at hval
      have ha := a.isLt
      have hb := b.isLt
      exact congrArg Sum.inr (Fin.ext (by omega) : a = b)

omit [NeZero n] in
/-- None of the neighbors coincide with the common vertex of the windows. -/
theorem neighbor_ne_center (hpn : 2*p-1 ≤ n) (m : ZMod n)
    (j : Fin (p-1) ⊕ Fin (p-1)) : neighbor p m j ≠ m := by
  intro h
  have he := congrArg (fun z : ZMod n => (z-m).val) h
  cases j with
  | inl j =>
    have hj := j.isLt
    simp only [neighbor, add_sub_cancel_left, sub_self, ZMod.val_zero] at he
    rw [ZMod.val_natCast_of_lt (by omega)] at he
    omega
  | inr j =>
    have hj := j.isLt
    have hd : m + ((j.val+1 : ℕ) : ZMod n) - (p : ZMod n) - m =
        ((n+j.val+1-p : ℕ) : ZMod n) := by
      push_cast [Nat.cast_sub (by omega : p ≤ n+j.val+1)]
      rw [ZMod.natCast_self]
      ring
    simp only [neighbor, hd, sub_self, ZMod.val_zero] at he
    rw [ZMod.val_natCast_of_lt (by omega)] at he
    omega

/-- A cyclic shift of one place drops one vertex and adds the following vertex. -/
theorem windowScore_succ_sub (hp : 0 < p) (x : Fin n → ℝ) (i : ZMod n) :
    windowScore p x (i+1) - windowScore p x i =
      x ⟨(i+1).val, ZMod.val_lt _⟩ - x ⟨(i+1-(p : ZMod n)).val, ZMod.val_lt _⟩ := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let v : ZMod n → ℝ := fun k => x ⟨k.val,ZMod.val_lt _⟩
  change (∑ d ∈ Finset.range (q+1), v (i+1-(d : ZMod n))) -
      (∑ d ∈ Finset.range (q+1), v (i-(d : ZMod n))) =
        v (i+1) - v (i+1-((q+1 : ℕ) : ZMod n))
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have he (d : ℕ) : i+1-((d+1 : ℕ) : ZMod n) = i-(d : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  simp only [Nat.cast_zero, sub_zero, he]
  ring

theorem windowScore_eq_line (hp : 0 < p) (hpn : p ≤ n) (x : Fin n → ℝ)
    (start : ℕ) (hs : start ≤ n-p) :
    windowScore p x ((start+p-1 : ℕ) : ZMod n) = lineScore p x start := by
  unfold windowScore lineScore
  rw [← Finset.sum_range_reflect (fun d => if h : start+d < n then x ⟨start+d,h⟩ else 0)]
  apply Finset.sum_congr rfl
  intro d hd
  have hdp := Finset.mem_range.mp hd
  have he : ((start+p-1 : ℕ) : ZMod n) - (d : ZMod n) =
      ((start + (p-1-d) : ℕ) : ZMod n) := by
    have heq : start + (p-1-d) = start+p-1-d := by omega
    rw [heq,Nat.cast_sub (by omega : d ≤ start+p-1)]
  have hlt : start+(p-1-d) < n := by omega
  simp only [dite_eq_left hlt]
  congr 1
  apply Fin.ext
  change (((start+p-1 : ℕ) : ZMod n) - (d : ZMod n)).val = start+(p-1-d)
  rw [he,ZMod.val_natCast_of_lt hlt]

private theorem val_sub_last (i : ZMod n) (hi : i.val < n-1) :
    (i - ((n-1 : ℕ) : ZMod n)).val = i.val + 1 := by
  have he : i - ((n-1 : ℕ) : ZMod n) = ((i.val + 1 : ℕ) : ZMod n) := by
    have hn : 0 < n := NeZero.pos n
    rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, zero_sub,
      sub_neg_eq_add, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [he, ZMod.val_natCast_of_lt (by omega)]

/-- The last-vertex cut in the cyclic model is exactly the frozen strict line-record event. -/
theorem frozen_event_iff (hp : 0 < p) (hpn : p ≤ n) (x : Fin n → ℝ) :
    (∀ start : ℕ, start < n-p → lineScore p x start < lineScore p x (n-p)) ↔
      Wins p (windowScore p x) ((n-1 : ℕ) : ZMod n) := by
  have hn : 0 < n := NeZero.pos n
  have hlast : n-p+p-1 = n-1 := by omega
  have ht := windowScore_eq_line hp hpn x (n-p) le_rfl
  rw [hlast] at ht
  constructor
  · intro h i hine hkeep
    have hi := ZMod.val_lt i
    have hinel : i.val ≠ n-1 := by
      intro he
      apply hine
      exact ZMod.val_injective _ (he.trans (ZMod.val_natCast_of_lt (by omega : n-1 < n)).symm)
    have hd := val_sub_last i (by omega)
    have hib : p-1 ≤ i.val := by
      by_contra! hbad
      apply hkeep
      unfold Discarded
      rw [hd]
      omega
    let start := i.val-(p-1)
    have hs : start < n-p := by dsimp [start]; omega
    have hi' : ((start+p-1 : ℕ) : ZMod n) = i := by
      have he : start+p-1 = i.val := by dsimp [start]; omega
      rw [he,ZMod.natCast_zmod_val]
    rw [ht, ← hi', windowScore_eq_line hp hpn x start hs.le]
    exact h start hs
  · intro h start hs
    let i : ZMod n := (start+p-1 : ℕ)
    have hiv : i.val = start+p-1 := by
      exact ZMod.val_natCast_of_lt (by omega)
    have hine : i ≠ ((n-1 : ℕ) : ZMod n) := by
      intro he
      have hval := congrArg ZMod.val he
      rw [hiv, ZMod.val_natCast_of_lt (by omega : n-1<n)] at hval
      omega
    have hkeep : ¬ Discarded p ((n-1 : ℕ) : ZMod n) i := by
      unfold Discarded
      rw [val_sub_last i (by omega)]
      omega
    have hw := h i hine hkeep
    change windowScore p x ((start+p-1 : ℕ) : ZMod n) < _ at hw
    rwa [windowScore_eq_line hp hpn x start hs.le, ht] at hw

/-- Predicate-level bridge to the exact target statement. -/
theorem frozen_literal_iff (hp : 0 < p) (hpn : p ≤ n) (x : Fin n → ℝ) :
    (let windowSum : ℕ → ℝ := fun start =>
      Finset.sum (Finset.range p) (fun offset =>
        if h : start + offset < n then x ⟨start+offset,h⟩ else 0)
     ∀ start : ℕ, start < n-p → windowSum start < windowSum (n-p)) ↔
      Wins p (windowScore p x) ((n-1 : ℕ) : ZMod n) :=
  frozen_event_iff hp hpn x

end CyclicWindowCount

