import Mathlib

namespace CyclicWindowCount

open scoped BigOperators

variable {n p : ℕ} [NeZero n]

/-- A cut ending at j removes exactly the first p−1 following cyclic windows. -/
def Discarded (p : ℕ) (j i : ZMod n) : Prop :=
  0 < (i-j).val ∧ (i-j).val < p

instance (p : ℕ) (j i : ZMod n) : Decidable (Discarded p j i) :=
  inferInstanceAs (Decidable (0 < (i-j).val ∧ (i-j).val < p))

/-- The strict record event for a given cut, for arbitrary cyclic window scores. -/
def Wins {R : Type*} [LT R] (p : ℕ) (w : ZMod n → R) (j : ZMod n) : Prop :=
  ∀ i, i ≠ j → ¬ Discarded p j i → w i < w j

/-- The number of successful cuts. -/
noncomputable def winCount {R : Type*} [LT R] (p : ℕ) (w : ZMod n → R) : ℕ := by
  classical
  exact (Finset.univ.filter (Wins p w)).card

/-- The p windows containing a vertex m. -/
def block (p : ℕ) (m : ZMod n) : Finset (ZMod n) :=
  (Finset.range p).image (fun d : ℕ => m + d)

omit [NeZero n] in
private theorem cast_val_of_lt {d : ℕ} (hd : d < n) :
    ((d : ZMod n)).val = d := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]

omit [NeZero n] in
private theorem block_card (hp : p ≤ n) (m : ZMod n) : (block p m).card = p := by
  unfold block
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  have ha' : a < n := (Finset.mem_range.mp ha).trans_le hp
  have hb' : b < n := (Finset.mem_range.mp hb).trans_le hp
  have he := congrArg ZMod.val (add_left_cancel h)
  rwa [cast_val_of_lt ha', cast_val_of_lt hb'] at he

theorem mem_block_iff (hp : p ≤ n) (m j : ZMod n) :
    j ∈ block p m ↔ (j-m).val < p := by
  constructor
  · intro h
    obtain ⟨d,hd, rfl⟩ := Finset.mem_image.mp h
    have hd' := Finset.mem_range.mp hd
    have he : m + (d : ZMod n) - m = d := by ring
    rwa [he, cast_val_of_lt (hd'.trans_le hp)]
  · intro h
    refine Finset.mem_image.mpr ⟨(j-m).val, Finset.mem_range.mpr h, ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring

/-- Regardless of the neighboring scores, a strict global maximum can only be terminal
or removed at a successful cut, giving at most p such cuts. -/
theorem winCount_le {R : Type*} [LinearOrder R] (hp : 0 < p) (w : ZMod n → R)
    (a : ZMod n) (ha : ∀ i, i ≠ a → w i < w a) : winCount p w ≤ p := by
  classical
  let S := (Finset.range p).image (fun d : ℕ => a - (d : ZMod n))
  have hs : Finset.univ.filter (Wins p w) ⊆ S := by
    intro j hj
    have hw := (Finset.mem_filter.mp hj).2
    by_cases hja : j = a
    · subst j
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, by simp⟩
    · have hd : Discarded p j a := by
        by_contra h
        exact (lt_asymm (ha j hja) (hw a (Ne.symm hja) h)).elim
      refine Finset.mem_image.mpr ⟨(a-j).val, Finset.mem_range.mpr hd.2, ?_⟩
      rw [ZMod.natCast_zmod_val]
      ring
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans_eq (Finset.card_range p))

/-- Distinct scores have a strict global maximum, so the cut count is bounded by p. -/
theorem winCount_le_of_injective {R : Type*} [LinearOrder R] (hp : 0 < p)
    (w : ZMod n → R) (hw : Function.Injective w) : winCount p w ≤ p := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ w ⟨0, Finset.mem_univ _⟩
  exact winCount_le hp w a (fun i hi => lt_of_le_of_ne (ha i (Finset.mem_univ _))
    (fun h => hi (hw h)))

/-- The p largest scores occur in the block containing m. -/
def Good {R : Type*} [LT R] (p : ℕ) (w : ZMod n → R) (m : ZMod n) : Prop :=
  ∀ i ∈ block p m, ∀ j ∉ block p m, w j < w i

/-- The deleted windows, represented as a finite set. -/
def removed (p : ℕ) (j : ZMod n) : Finset (ZMod n) :=
  (Finset.Ico 1 p).image (fun d : ℕ => j + d)

private theorem mem_removed_iff (hp : p ≤ n) (j i : ZMod n) :
    i ∈ removed p j ↔ Discarded p j i := by
  constructor
  · intro h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hd
    unfold Discarded
    have he : j + (d : ZMod n) - j = d := by ring
    rw [he, cast_val_of_lt (hhi.trans_le hp)]
    omega
  · intro h
    refine Finset.mem_image.mpr ⟨(i-j).val, Finset.mem_Ico.mpr ⟨h.1,h.2⟩, ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring

omit [NeZero n] in
private theorem removed_card_le (p : ℕ) (j : ZMod n) : (removed p j).card ≤ p-1 := by
  unfold removed
  exact Finset.card_image_le.trans_eq (Nat.card_Ico 1 p)

/-- If the p dominant windows are in the block, no terminal cut outside it wins. -/
theorem winning_mem_block {R : Type*} [LinearOrder R] (hp : 0 < p) (hpn : p ≤ n)
    (w : ZMod n → R) (m j : ZMod n) (hg : Good p w m) (hw : Wins p w j) :
    j ∈ block p m := by
  by_contra hj
  have hs : block p m ⊆ removed p j := by
    intro i hi
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    apply (mem_removed_iff hpn j i).2
    by_contra hd
    exact (lt_asymm (hg i hi j hj) (hw i hne hd)).elim
  have hc := (Finset.card_le_card hs).trans (removed_card_le p j)
  rw [block_card hpn] at hc
  omega

/-- The strict local record criterion in the block. -/
def LocalRecord {R : Type*} [LT R] (w : ZMod n → R) (m : ZMod n) (j : ℕ) : Prop :=
  ∀ i < j, w (m + (i : ZMod n)) < w (m + (j : ZMod n))

omit [NeZero n] in
private theorem block_dist_forward (hpn : p ≤ n) {i j : ℕ}
    (hij : i < j) (hj : j < p) (m : ZMod n) :
    ((m + (j : ZMod n)) - (m + (i : ZMod n))).val = j-i := by
  have he : (m + (j : ZMod n)) - (m + (i : ZMod n)) = ((j-i : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hij.le]
    ring
  rw [he, cast_val_of_lt (by omega)]

omit [NeZero n] in
private theorem block_dist_backward (hpn : 2*p-1 ≤ n) {i j : ℕ}
    (hij : i < j) (hj : j < p) (m : ZMod n) :
    p ≤ ((m + (i : ZMod n)) - (m + (j : ZMod n))).val := by
  have he : (m + (i : ZMod n)) - (m + (j : ZMod n)) =
      ((n+i-j : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega : j ≤ n+i), Nat.cast_add, ZMod.natCast_self, zero_add]
    ring
  rw [he, cast_val_of_lt (by omega)]
  omega

omit [NeZero n] in
/-- For a cut within the block of dominant windows, winning is exactly being a strict
record within that ordered block. -/
theorem wins_iff_local {R : Type*} [LinearOrder R] (hp : 0 < p) (hpn : 2*p-1 ≤ n)
    (w : ZMod n → R) (m : ZMod n) (hg : Good p w m)
    (j : ℕ) (hj : j < p) :
    Wins p w (m + (j : ZMod n)) ↔ LocalRecord w m j := by
  have hp' : p ≤ n := by omega
  have hjmem : m + (j : ZMod n) ∈ block p m :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj,rfl⟩
  constructor
  · intro hw i hi
    have hne : m + (i : ZMod n) ≠ m + (j : ZMod n) := by
      intro h
      have he := congrArg ZMod.val (add_left_cancel h)
      rw [cast_val_of_lt (by omega : i < n), cast_val_of_lt (by omega : j < n)] at he
      omega
    have hd := block_dist_backward hpn hi hj m
    exact hw _ hne (fun hr => (not_lt_of_ge hd) hr.2)
  · intro h i hine hkeep
    by_cases himem : i ∈ block p m
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp himem
      have hrp := Finset.mem_range.mp hr
      by_cases hrj : r < j
      · exact h r hrj
      · have hjr : j < r := by
          by_contra! hh
          have he : r = j := by omega
          exact hine (by rw [he])
        have hd := block_dist_forward hp' hjr hrp m
        exfalso
        apply hkeep
        unfold Discarded
        rw [hd]
        omega
    · exact hg _ hjmem i himem

/-- The number of strict records within the ordered block. -/
noncomputable def localCount {R : Type*} [LT R] (p : ℕ) (w : ZMod n → R) (m : ZMod n) : ℕ := by
  classical
  exact ((Finset.range p).filter (LocalRecord w m)).card

omit [NeZero n] in
theorem localCount_le {R : Type*} [LT R] (w : ZMod n → R) (m : ZMod n) : localCount p w m ≤ p := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range p)

/-- Under dominance, every successful cut is one of the local record positions, and
every local record position gives a successful cut. -/
theorem winCount_eq_localCount {R : Type*} [LinearOrder R] (hp : 0 < p)
    (hpn : 2*p-1 ≤ n) (w : ZMod n → R) (m : ZMod n) (hg : Good p w m) :
    winCount p w = localCount p w m := by
  classical
  have hset : Finset.univ.filter (Wins p w) =
      ((Finset.range p).filter (LocalRecord w m)).image (fun j : ℕ => m+(j : ZMod n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hw
      have hi := winning_mem_block hp (by omega) w m i hg hw
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      have hjp := Finset.mem_range.mp hj
      exact ⟨j, ⟨hjp, (wins_iff_local hp hpn w m hg j hjp).mp hw⟩, rfl⟩
    · rintro ⟨j,⟨hjp,hr⟩,rfl⟩
      exact (wins_iff_local hp hpn w m hg j hjp).mpr hr
  unfold winCount localCount
  rw [hset, Finset.card_image_of_injOn]
  intro a ha b hb h
  have ha' := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have hb' := (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  have he := congrArg ZMod.val (add_left_cancel h)
  rwa [cast_val_of_lt (by omega : a < n), cast_val_of_lt (by omega : b < n)] at he

/-- Pointwise error estimate underlying the expectation comparison. -/
theorem count_error_bound {R : Type*} [LinearOrder R] (hp : 0 < p)
    (hpn : 2*p-1 ≤ n) (w : ZMod n → R) (hw : Function.Injective w) (m : ZMod n) :
    letI : Decidable (Good p w m) := Classical.propDecidable _
    |(winCount p w : ℝ) - (localCount p w m : ℝ)| ≤
      if Good p w m then 0 else (p : ℝ) := by
  classical
  have hW := winCount_le_of_injective hp w hw
  have hB := localCount_le w m (p := p)
  by_cases hg : Good p w m
  · simp [hg, winCount_eq_localCount hp hpn w m hg]
  · rw [ite_eq_right hg, abs_le]
    have hw' : (winCount p w : ℝ) ≤ (p : ℝ) := by exact_mod_cast hW
    have hb' : (localCount p w m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hB
    have hW0 : 0 ≤ (winCount p w : ℝ) := by positivity
    have hB0 : 0 ≤ (localCount p w m : ℝ) := by positivity
    constructor <;> linarith

end CyclicWindowCount

