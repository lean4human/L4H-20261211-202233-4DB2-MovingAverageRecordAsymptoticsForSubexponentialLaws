import CanonicalBlocks

namespace BlockCycles

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered canonical blocks of all labels. -/
def Ordered (a : α → ℝ) (bs : List (List α)) : Prop :=
  bs.flatten.Nodup ∧ (∀ x : α, x ∈ bs.flatten) ∧
  (∀ b ∈ bs, b ≠ [] ∧ Canonical a b) ∧
  bs.Pairwise (fun b c => mean a b < mean a c)

private theorem same_blocks {a : α → ℝ} (hg : GenericMeans a) (bs cs : List (List α))
    (hb : Ordered a bs) (hc : Ordered a cs) (he : permOfBlocks bs = permOfBlocks cs) :
    ∀ b ∈ bs, b ∈ cs := by
  intro b hbb
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil b (hb.2.2.1 b hbb).1
  obtain ⟨c,hcc,hxc⟩ := List.mem_flatten.mp (hc.2.1 x)
  have hr := recovery bs cs hb.1 hc.1 he b c hbb hcc x hx hxc
  let : NeZero b.length := ⟨by
    intro h
    exact (hb.2.2.1 b hbb).1 (List.length_eq_zero_iff.mp h)⟩
  obtain ⟨w,_,hu⟩ := existsUnique_canonical_of_generic a hg b ((List.nodup_flatten.mp hb.1).1 b hbb)
  have hb' := hu b ⟨⟨0,by simp⟩,(hb.2.2.1 b hbb).2⟩
  have hc' := hu c ⟨hr,(hc.2.2.1 c hcc).2⟩
  rwa [hb'.trans hc'.symm]

/-- A permutation uniquely determines an ordered list of canonical blocks. -/
theorem ordered_injective (a : α → ℝ) (hg : GenericMeans a) (bs cs : List (List α))
    (hb : Ordered a bs) (hc : Ordered a cs) (he : permOfBlocks bs = permOfBlocks cs) : bs = cs := by
  have hbc := same_blocks hg bs cs hb hc he
  have hcb := same_blocks hg cs bs hc hb he.symm
  have hbnd : bs.Nodup := hb.2.2.2.imp (fun h => fun H => by subst_vars; exact (lt_irrefl _ h))
  have hcnd : cs.Nodup := hc.2.2.2.imp (fun h => fun H => by subst_vars; exact (lt_irrefl _ h))
  have hp := (List.perm_ext_iff_of_nodup hbnd hcnd).mpr (fun b => ⟨hbc b,hcb b⟩)
  -- Use a strict comparison with equality allowed to recover the sorted sequence.
  let r : List α → List α → Prop := fun b c => b = c ∨ mean a b < mean a c
  refine List.Perm.eq_of_pairwise (le := r) ?_ ?_ ?_ hp
  · intro b c _ _ h₁ h₂
    rcases h₁ with h | h
    · exact h
    rcases h₂ with h' | h'
    · exact h'.symm
    · exact (lt_asymm h h').elim
  · exact hb.2.2.2.imp Or.inr
  · exact hc.2.2.2.imp Or.inr

end BlockCycles

