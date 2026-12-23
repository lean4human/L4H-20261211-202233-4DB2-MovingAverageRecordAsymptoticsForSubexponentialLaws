import Mathlib

/- The finite cyclic shift lemma for the Sparre Andersen convex-minorant argument. -/
namespace CenteredCycle

open scoped BigOperators

variable {n : ℕ} [NeZero n]

/-- Sum of the first k increments when starting at a specified index. -/
def prefixSum (a : ZMod n → ℝ) (s : ZMod n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, a (s + (j : ZMod n))

/-- Prefix heights relative to the vertex with index zero. -/
def height (a : ZMod n → ℝ) (s : ZMod n) : ℝ :=
  prefixSum a 0 s.val

omit [NeZero n] in
private theorem prefix_succ (a : ZMod n → ℝ) (s : ZMod n) (k : ℕ) :
    prefixSum a s (k+1) = prefixSum a s k + a (s+(k : ZMod n)) := by
  unfold prefixSum
  exact Finset.sum_range_succ _ _

private theorem height_step (a : ZMod n → ℝ) (hz : prefixSum a 0 n = 0) (s : ZMod n) :
    height a (s+1) - height a s = a s := by
  have hs := ZMod.val_lt s
  have hstep := prefix_succ a 0 s.val
  rw [zero_add, ZMod.natCast_zmod_val] at hstep
  unfold height
  by_cases hl : s.val+1 < n
  · have he : s+1 = ((s.val+1 : ℕ) : ZMod n) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [he,ZMod.val_natCast_of_lt hl,hstep]
    ring
  · have he : s.val+1 = n := by omega
    have hzero : s+1=0 := by
      rw [← Nat.cast_one, ← ZMod.natCast_zmod_val s, ← Nat.cast_add, he,ZMod.natCast_self]
    rw [he,hz] at hstep
    rw [hzero, ZMod.val_zero]
    change prefixSum a 0 0 - prefixSum a 0 s.val = a s
    have h0 : prefixSum a 0 0 = 0 := by simp [prefixSum]
    rw [h0]
    linarith

/-- With zero total increment, every rotated partial sum is a difference of heights
at the corresponding two cyclic vertices. -/
theorem prefix_eq_height_sub (a : ZMod n → ℝ) (hz : prefixSum a 0 n = 0)
    (s : ZMod n) (k : ℕ) :
    prefixSum a s k = height a (s+(k : ZMod n)) - height a s := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [prefix_succ, ih]
    have he : s+((k+1 : ℕ) : ZMod n) = s+(k : ZMod n)+1 := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    rw [he]
    linarith [height_step a hz (s+(k : ZMod n))]

/-- All proper nonempty prefixes of the shifted sequence have strictly positive sum. -/
def PositivePrefixes (a : ZMod n → ℝ) (s : ZMod n) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → 0 < prefixSum a s k

/-- Positive shifted prefixes characterize the strict minimum of the circular heights. -/
theorem positivePrefixes_iff_minimum (a : ZMod n → ℝ) (hz : prefixSum a 0 n = 0) (s : ZMod n) :
    PositivePrefixes a s ↔ ∀ t, t ≠ s → height a s < height a t := by
  constructor
  · intro h t ht
    let k := (t-s).val
    have hk : 0 < k := by
      by_contra! hn
      exact ht (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp (by dsimp [k] at hn; omega)))
    have he : s + (k : ZMod n) = t := by
      dsimp [k]
      rw [ZMod.natCast_zmod_val]
      ring
    have hp := h k hk (ZMod.val_lt _)
    rw [prefix_eq_height_sub a hz, he] at hp
    linarith
  · intro h k hk hkn
    have hne : s+(k : ZMod n) ≠ s := by
      intro he
      have h0 : (k : ZMod n) = 0 := by
        exact add_left_cancel (he.trans (add_zero s).symm)
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hv
      omega
    rw [prefix_eq_height_sub a hz]
    exact sub_pos.mpr (h _ hne)

/-- For a zero-sum sequence whose cyclic heights are pairwise distinct, there is exactly
one starting index with every proper nonempty prefixSum strictly positive. -/
theorem existsUnique_positivePrefixes (a : ZMod n → ℝ) (hz : prefixSum a 0 n = 0)
    (hinj : Function.Injective (height a)) :
    ∃! s, PositivePrefixes a s := by
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image Finset.univ (height a) ⟨0,Finset.mem_univ _⟩
  have hm : ∀ t, t ≠ s → height a s < height a t := fun t ht =>
    lt_of_le_of_ne (hs t (Finset.mem_univ _)) (fun h => ht (hinj h).symm)
  refine ⟨s,(positivePrefixes_iff_minimum a hz s).mpr hm,?_⟩
  intro t ht
  by_contra h
  exact (lt_asymm (hm t h) ((positivePrefixes_iff_minimum a hz t).mp ht s (Ne.symm h))).elim

end CenteredCycle

