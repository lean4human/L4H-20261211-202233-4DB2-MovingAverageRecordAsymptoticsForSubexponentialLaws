import FlattenOrdered

namespace BlockCycles

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A linear order of all the labels. -/
def CompleteWord (l : List α) : Prop := l.Nodup ∧ ∀ x : α, x ∈ l

omit [Fintype α] [DecidableEq α] in
private theorem ordered_to_core (a : α → ℝ) {bs : List (List α)} (hb : Ordered a bs) :
    OrderedCore a bs := ⟨hb.2.2.1,hb.2.2.2⟩

/-- Ordered canonical blocks correspond bijectively to their flattened words. -/
noncomputable def flattenEquiv (a : α → ℝ) (hg : GenericMeans a) :
    {bs : List (List α) // Ordered a bs} ≃ {l : List α // CompleteWord l} :=
  Equiv.ofBijective (fun bs => ⟨bs.val.flatten,bs.prop.1,bs.prop.2.1⟩)
    ⟨fun b c h => Subtype.ext (orderedCore_flatten_injective a _ _
      (ordered_to_core a b.prop) (ordered_to_core a c.prop) (congrArg Subtype.val h)),
      fun l => by
        obtain ⟨bs,hb,hflat⟩ := exists_orderedCore a hg l.val l.prop.1
        have hordered : Ordered a bs := ⟨by rw [hflat]; exact l.prop.1,
          by rw [hflat]; exact l.prop.2,hb.1,hb.2⟩
        exact ⟨⟨bs,hordered⟩,Subtype.ext hflat⟩⟩

/-- The desired bijection from ordered words to cycle permutations. -/
noncomputable def wordCycleEquiv (a : α → ℝ) (hg : GenericMeans a) :
    {l : List α // CompleteWord l} ≃ Perm α :=
  (flattenEquiv a hg).symm.trans (orderedEquiv a hg)

def PositiveWord (a : α → ℝ) (l : List α) : Prop :=
  ∀ k, 0 < k → k ≤ l.length → 0 < ((l.take k).map a).sum

def PositiveCycles (a : α → ℝ) (σ : Perm α) : Prop :=
  ∀ x : α, 0 < ((cycleWord σ x).map a).sum

omit [Fintype α] [DecidableEq α] in
private theorem mean_pos_iff (a : α → ℝ) (b : List α) (hb : b ≠ []) :
    0 < mean a b ↔ 0 < (b.map a).sum := by
  unfold mean
  have hp : (0:ℝ) < b.length := by exact_mod_cast List.length_pos_of_ne_nil hb
  rw [lt_div_iff₀ hp,zero_mul]

omit [Fintype α] [DecidableEq α] in
/-- The all-positive prefix property of a word is equivalent to positivity of
all the means of its ordered canonical blocks. -/
theorem positiveWord_iff_blockMeans (a : α → ℝ) (bs : List (List α))
    (h : OrderedCore a bs) :
    PositiveWord a bs.flatten ↔ ∀ b ∈ bs, 0 < mean a b := by
  cases bs with
  | nil => simp [PositiveWord]; omega
  | cons b bs =>
    have hne := (h.1 b (by simp)).1
    have hpos := List.length_pos_of_ne_nil hne
    constructor
    · intro hp c hc
      have hbp := hp b.length hpos (by rw [List.flatten_cons,List.length_append]; omega)
      rw [List.flatten_cons,List.take_left] at hbp
      have hm := (mean_pos_iff a b hne).mpr hbp
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hm
      · exact hm.trans ((List.pairwise_cons.mp h.2).1 c hc)
    · intro hp k hk hkn
      have hbp := hp b (by simp)
      have hmin : mean a b ≤ mean a ((b::bs).flatten.take k) := by
        by_cases he : k = b.length
        · rw [he,List.flatten_cons,List.take_left]
        · exact (first_block_minimum a b bs h hk hkn he).le
      have ht : ((b::bs).flatten.take k) ≠ [] := by
        intro he
        have hz := congrArg List.length he
        rw [List.length_take,min_eq_left hkn] at hz
        simp at hz
        omega
      exact (mean_pos_iff a _ ht).mp (hbp.trans_le hmin)

/-- In the cycle permutation, each cycle sum is precisely the sum of the corresponding
block, so all-positive cycle sums are equivalent to all-positive block means. -/
theorem positiveCycles_iff_blockMeans (a : α → ℝ) (bs : List (List α))
    (h : Ordered a bs) :
    PositiveCycles a (permOfBlocks bs) ↔ ∀ b ∈ bs, 0 < mean a b := by
  have heq (b : List α) (hb : b ∈ bs) (x : α) (hx : x ∈ b) :
      ((cycleWord (permOfBlocks bs) x).map a).sum = (b.map a).sum := by
    have hcnd := cycleWord_nodup (permOfBlocks bs) x
    have hbnd := (List.nodup_flatten.mp h.1).1 b hb
    have hp := (List.perm_ext_iff_of_nodup hcnd hbnd).mpr
      (fun y => (mem_cycleWord (permOfBlocks bs) x y).trans (sameCycle_iff_block bs h.1 b hb x hx y))
    exact (hp.map a).sum_eq
  constructor
  · intro hp b hb
    have hne := (h.2.2.1 b hb).1
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b hne
    have hp' := hp x
    rw [heq b hb x hx] at hp'
    exact (mean_pos_iff a b hne).mpr hp'
  · intro hp x
    obtain ⟨b,hb,hx⟩ := List.mem_flatten.mp (h.2.1 x)
    rw [show ((cycleWord (permOfBlocks bs) x).map a).sum = _ from heq b hb x hx]
    exact (mean_pos_iff a b (h.2.2.1 b hb).1).mp (hp b hb)

/-- The cycle/word bijection preserves positivity in the sense needed by the
Sparre Andersen counting argument. -/
theorem wordCycleEquiv_positive (a : α → ℝ) (hg : GenericMeans a)
    (l : {l : List α // CompleteWord l}) :
    PositiveWord a l.val ↔ PositiveCycles a (wordCycleEquiv a hg l) := by
  let bs := (flattenEquiv a hg).symm l
  have he : bs.val.flatten = l.val := by
    exact congrArg Subtype.val ((flattenEquiv a hg).apply_symm_apply l)
  change PositiveWord a l.val ↔ PositiveCycles a (permOfBlocks bs.val)
  rw [← he,positiveWord_iff_blockMeans a bs.val (ordered_to_core a bs.prop),
    positiveCycles_iff_blockMeans a bs.val bs.prop]

/-- Number of cycles after applying the bijection equals number of greedy blocks. -/
theorem wordCycleEquiv_count (a : α → ℝ) (hg : GenericMeans a)
    (l : {l : List α // CompleteWord l}) :
    CyclePolynomial.count (wordCycleEquiv a hg l) = ((flattenEquiv a hg).symm l).val.length := by
  let bs := (flattenEquiv a hg).symm l
  change CyclePolynomial.count (permOfBlocks bs.val) = bs.val.length
  exact cycleCount_eq_length bs.val bs.prop.1 (fun b hb => (bs.prop.2.2.1 b hb).1) bs.prop.2.1

end BlockCycles

