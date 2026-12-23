import Mathlib

/- Recover disjoint cyclic blocks from their product permutation. Together with
   the greedy chord uniqueness and the unique positive centered cyclic shift,
   this supplies the inverse map used by the Sparre Andersen argument. -/

namespace BlockCycles

open Equiv Equiv.Perm
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Concatenate the cyclic permutations of disjoint lists. -/
def permOfBlocks (blocks : List (List α)) : Perm α :=
  (blocks.map List.formPerm).prod

private theorem apply_of_not_mem (blocks : List (List α)) (x : α)
    (hx : x ∉ blocks.flatten) : permOfBlocks blocks x = x := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    have hb : x ∉ b := fun h => hx (List.mem_append_left _ h)
    have hbs : x ∉ bs.flatten := fun h => hx (List.mem_append_right _ h)
    change b.formPerm (permOfBlocks bs x) = x
    rw [ih hbs, List.formPerm_apply_of_notMem hb]

/-- On a block, the product permutation acts as that block's cyclic permutation. -/
theorem permOfBlocks_apply (blocks : List (List α)) (hdis : blocks.Pairwise List.Disjoint)
    (b : List α) (hb : b ∈ blocks) (x : α) (hx : x ∈ b) :
    permOfBlocks blocks x = b.formPerm x := by
  induction blocks with
  | nil => simp at hb
  | cons a as ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · have hn : x ∉ as.flatten := by
        intro he
        obtain ⟨c,hc,hxc⟩ := List.mem_flatten.mp he
        exact (List.pairwise_cons.mp hdis).1 c hc hx hxc
      change b.formPerm (permOfBlocks as x) = _
      rw [apply_of_not_mem as x hn]
    · have htail := (List.pairwise_cons.mp hdis).2
      change a.formPerm (permOfBlocks as x) = _
      rw [ih htail hb]
      have hy : b.formPerm x ∈ b := by
        exact List.formPerm_apply_mem_of_mem hx
      exact List.formPerm_apply_of_notMem (fun h => (List.pairwise_cons.mp hdis).1 b hb h hy)

/-- For distinct disjoint blocks, a cycle never leaves its own block. -/
private theorem cycle_stays (blocks : List (List α)) (hdis : blocks.Pairwise List.Disjoint)
    (b : List α) (hb : b ∈ blocks) (x : α) (hx : x ∈ b) (k : ℕ) :
    (permOfBlocks blocks ^ k) x ∈ b := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ',mul_apply,permOfBlocks_apply blocks hdis b hb _ ih]
    exact List.formPerm_apply_mem_of_mem ih

/-- The same-cycle class of a label equals its original block, including singletons. -/
theorem sameCycle_iff_block [Finite α] (blocks : List (List α))
    (hnd : blocks.flatten.Nodup) (b : List α) (hb : b ∈ blocks) (x : α) (hx : x ∈ b) (y : α) :
    (permOfBlocks blocks).SameCycle x y ↔ y ∈ b := by
  obtain ⟨hn,hdis⟩ := List.nodup_flatten.mp hnd
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
    exact cycle_stays blocks hdis b hb x hx k
  · intro hy
    by_cases hxy : x = y
    · exact hxy.sameCycle _
    · have hlen : 2 ≤ b.length := by
        cases b with
        | nil => simp at hx
        | cons a l =>
          cases l with
          | nil => simp at hx hy; exact (hxy (hx.trans hy.symm)).elim
          | cons c l => simp
      have hbc : b.formPerm.SameCycle x y :=
        (List.isCycle_formPerm (hn b hb) hlen).sameCycle
          ((List.formPerm_apply_mem_ne_self_iff _ (hn b hb) _ hx).2 hlen)
          ((List.formPerm_apply_mem_ne_self_iff _ (hn b hb) _ hy).2 hlen)
      obtain ⟨k,hk⟩ := hbc.exists_nat_pow_eq
      have he (r : ℕ) : (permOfBlocks blocks ^ r) x = (b.formPerm ^ r) x := by
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [pow_succ',mul_apply,permOfBlocks_apply blocks hdis b hb _ (cycle_stays blocks hdis b hb x hx r),
            ih,pow_succ',mul_apply]
      exact ⟨k,by rw [zpow_natCast,he,hk]⟩

/-- Two block words that cover the same labels and encode the same permutation
recover the same block, up to rotation, at each label. -/
theorem recovery [Finite α] (bs cs : List (List α))
    (hb : bs.flatten.Nodup) (hc : cs.flatten.Nodup)
    (he : permOfBlocks bs = permOfBlocks cs)
    (b c : List α) (hbb : b ∈ bs) (hcc : c ∈ cs) (x : α) (hxb : x ∈ b) (hxc : x ∈ c) :
    b ~r c := by
  have hmem (y : α) : y ∈ b ↔ y ∈ c := by
    rw [← sameCycle_iff_block bs hb b hbb x hxb y,
      ← sameCycle_iff_block cs hc c hcc x hxc y,he]
  obtain ⟨hbn,hbd⟩ := List.nodup_flatten.mp hb
  obtain ⟨hcn,hcd⟩ := List.nodup_flatten.mp hc
  have hp : b.formPerm = c.formPerm := by
    ext y
    by_cases hy : y ∈ b
    · rw [← permOfBlocks_apply bs hbd b hbb y hy,
        ← permOfBlocks_apply cs hcd c hcc y ((hmem y).mp hy),he]
    · rw [List.formPerm_apply_of_notMem hy, List.formPerm_apply_of_notMem (fun hh => hy ((hmem y).mpr hh))]
  rcases (List.formPerm_eq_formPerm_iff (hbn b hbb) (hcn c hcc)).mp hp with h | h
  · exact h
  · have hbl : b = [x] := by
      cases b with
      | nil => simp at hxb
      | cons y ys =>
        have hys : ys = [] := by
          cases ys with
          | nil => rfl
          | cons z zs => simp at h
        subst ys
        have he : x = y := by simpa using hxb
        simp [he]
    have hcl : c = [x] := by
      cases c with
      | nil => simp at hxc
      | cons y ys =>
        have hys : ys = [] := by
          cases ys with
          | nil => rfl
          | cons z zs => simp at h
        subst ys
        have he : x = y := by simpa using hxc
        simp [he]
    rw [hbl,hcl]

end BlockCycles

