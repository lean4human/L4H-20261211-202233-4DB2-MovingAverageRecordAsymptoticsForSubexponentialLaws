import BlockCycles
import CyclePolynomial

namespace BlockCycles

open Equiv Equiv.Perm
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem blocks_nodup (bs : List (List α)) (hn : bs.flatten.Nodup)
    (hne : ∀ b ∈ bs, b ≠ []) : bs.Nodup := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hnd,hdis⟩ := List.nodup_flatten.mp hn
    refine List.nodup_cons.mpr ⟨?_,?_⟩
    · intro hb
      have hbb : b.Disjoint b := (List.pairwise_cons.mp hdis).1 b hb
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b (hne b (by simp))
      exact hbb hx hx
    · have ht : bs.flatten.Nodup := List.nodup_flatten.mpr
        ⟨fun a ha => hnd a (List.mem_cons_of_mem _ ha),(List.pairwise_cons.mp hdis).2⟩
      exact ih ht (fun a ha => hne a (List.mem_cons_of_mem _ ha))

omit [Fintype α] [DecidableEq α] in
private theorem disjoint_of_ne_mem {bs : List (List α)} (hd : bs.Pairwise List.Disjoint)
    {b c : List α} (hb : b ∈ bs) (hc : c ∈ bs) (hne : b ≠ c) : b.Disjoint c := by
  induction bs with
  | nil => simp at hb
  | cons a as ih =>
    obtain ⟨hhd,ht⟩ := List.pairwise_cons.mp hd
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hhd c (List.mem_cons.mp hc |>.resolve_left (Ne.symm hne))
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact (hhd b (List.mem_cons.mp hb |>.resolve_left hne)).symm
      · exact ih ht hb hc

/-- The cycle quotient of a partition's product is equivalent to the collection of
its nonempty blocks. In particular, singleton cycles contribute one each. -/
noncomputable def blockQuotientEquiv (bs : List (List α)) (hn : bs.flatten.Nodup)
    (hne : ∀ b ∈ bs, b ≠ []) (hcover : ∀ x : α, x ∈ bs.flatten) :
    {b : List α // b ∈ bs.toFinset} ≃ Quotient (SameCycle.setoid (permOfBlocks bs)) := by
  classical
  let representative (b : {b : List α // b ∈ bs.toFinset}) : α :=
    Classical.choose (List.exists_mem_of_ne_nil b.val (hne b.val (List.mem_toFinset.mp b.prop)))
  have hrep (b : {b : List α // b ∈ bs.toFinset}) : representative b ∈ b.val :=
    Classical.choose_spec (List.exists_mem_of_ne_nil b.val (hne b.val (List.mem_toFinset.mp b.prop)))
  let f (b : {b : List α // b ∈ bs.toFinset}) : Quotient (SameCycle.setoid (permOfBlocks bs)) :=
    Quotient.mk _ (representative b)
  have hi : Function.Injective f := by
    intro b c he
    have hrel : (permOfBlocks bs).SameCycle (representative b) (representative c) :=
      Quotient.exact he
    have hx := (sameCycle_iff_block bs hn b.val (List.mem_toFinset.mp b.prop)
      (representative b) (hrep b) (representative c)).mp hrel
    apply Subtype.ext
    have hdis := (List.nodup_flatten.mp hn).2
    by_contra h
    have hbc := disjoint_of_ne_mem hdis (List.mem_toFinset.mp b.prop)
      (List.mem_toFinset.mp c.prop) h
    exact hbc hx (hrep c)
  have hs : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn q (fun x => ?_)
    obtain ⟨b,hb,hxb⟩ := List.mem_flatten.mp (hcover x)
    let c : {b : List α // b ∈ bs.toFinset} := ⟨b,List.mem_toFinset.mpr hb⟩
    refine ⟨c,Quotient.sound ?_⟩
    exact (sameCycle_iff_block bs hn b hb (representative c) (hrep c) x).mpr hxb
  exact Equiv.ofBijective f ⟨hi,hs⟩

theorem cycleCount_eq_length (bs : List (List α)) (hn : bs.flatten.Nodup)
    (hne : ∀ b ∈ bs, b ≠ []) (hcover : ∀ x : α, x ∈ bs.flatten) :
    CyclePolynomial.count (permOfBlocks bs) = bs.length := by
  have h := (Nat.card_congr (blockQuotientEquiv bs hn hne hcover)).symm
  rw [Nat.card_eq_fintype_card (α := ↥bs.toFinset), Fintype.card_coe,
    List.toFinset_card_of_nodup (blocks_nodup bs hn hne)] at h
  exact h

end BlockCycles

