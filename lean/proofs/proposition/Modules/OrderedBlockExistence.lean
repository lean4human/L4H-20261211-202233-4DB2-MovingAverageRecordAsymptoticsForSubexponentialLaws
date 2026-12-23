import OrderedBlocks

namespace BlockCycles

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A cycle word containing x, also when x is a fixed point. -/
noncomputable def cycleWord (σ : Perm α) (x : α) : List α :=
  if σ x = x then [x] else σ.toList x

theorem mem_cycleWord (σ : Perm α) (x y : α) :
    y ∈ cycleWord σ x ↔ σ.SameCycle x y := by
  unfold cycleWord
  split_ifs with h
  · simp only [List.mem_singleton]
    exact ⟨fun he => he.symm.sameCycle σ,fun hs => (hs.eq_of_left h).symm⟩
  · rw [mem_toList_iff]
    simp [mem_support,h]

theorem cycleWord_nodup (σ : Perm α) (x : α) : (cycleWord σ x).Nodup := by
  unfold cycleWord
  split_ifs
  · simp
  · exact nodup_toList σ x

private theorem cycleWord_ne_nil (σ : Perm α) (x : α) : cycleWord σ x ≠ [] := by
  have h := (mem_cycleWord σ x x).mpr SameCycle.rfl
  intro he
  rw [he] at h
  exact List.not_mem_nil h

private theorem cycleWord_apply (σ : Perm α) (x y : α)
    (hy : y ∈ cycleWord σ x) : (cycleWord σ x).formPerm y = σ y := by
  have hs := (mem_cycleWord σ x y).mp hy
  unfold cycleWord
  split_ifs with h
  · have he := hs.eq_of_left h
    subst y
    simp [h]
  · rw [formPerm_toList,hs.cycleOf_apply]

/-- Canonical representative of a permutation cycle. -/
noncomputable def canonicalCycle (a : α → ℝ) (hg : GenericMeans a) (σ : Perm α)
    (x : α) : List α := by
  have : NeZero (cycleWord σ x).length := ⟨fun h => cycleWord_ne_nil σ x (List.length_eq_zero_iff.mp h)⟩
  exact Classical.choose (existsUnique_canonical_of_generic a hg _ (cycleWord_nodup σ x)).exists

private theorem canonicalCycle_spec (a : α → ℝ) (hg : GenericMeans a) (σ : Perm α) (x : α) :
    cycleWord σ x ~r canonicalCycle a hg σ x ∧ Canonical a (canonicalCycle a hg σ x) := by
  let : NeZero (cycleWord σ x).length := ⟨fun h => cycleWord_ne_nil σ x (List.length_eq_zero_iff.mp h)⟩
  unfold canonicalCycle
  exact Classical.choose_spec (existsUnique_canonical_of_generic a hg _ (cycleWord_nodup σ x)).exists

private theorem canonical_mem (a : α → ℝ) (hg : GenericMeans a) (σ : Perm α) (x y : α) :
    y ∈ canonicalCycle a hg σ x ↔ σ.SameCycle x y := by
  rw [← (canonicalCycle_spec a hg σ x).1.perm.mem_iff,mem_cycleWord]

private theorem canonical_nodup (a : α → ℝ) (hg : GenericMeans a) (σ : Perm α) (x : α) :
    (canonicalCycle a hg σ x).Nodup :=
  (canonicalCycle_spec a hg σ x).1.perm.nodup_iff.mp (cycleWord_nodup σ x)

private theorem canonical_apply (a : α → ℝ) (hg : GenericMeans a) (σ : Perm α) (x y : α)
    (hy : y ∈ canonicalCycle a hg σ x) : (canonicalCycle a hg σ x).formPerm y = σ y := by
  have h := (canonicalCycle_spec a hg σ x).1
  rw [← List.formPerm_eq_of_isRotated (cycleWord_nodup σ x) h]
  exact cycleWord_apply σ x y (h.perm.mem_iff.mpr hy)

/-- Every permutation admits an ordered list of canonical blocks, whose product is
the original permutation. -/
theorem ordered_exists (a : α → ℝ) (hg : GenericMeans a) (σ : Perm α) :
    ∃ bs, Ordered a bs ∧ permOfBlocks bs = σ := by
  classical
  let Q := Quotient (SameCycle.setoid σ)
  have : Finite Q := Finite.of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective
  let : Fintype Q := Fintype.ofFinite Q
  let cl : Q → List α := fun q => canonicalCycle a hg σ q.out
  let ls : List Q := Finset.univ.toList
  let raw := ls.map cl
  have hcl (q : Q) (x : α) : x ∈ cl q ↔ σ.SameCycle q.out x := canonical_mem a hg σ _ _
  have hcldis (q r : Q) (hqr : q ≠ r) : (cl q).Disjoint (cl r) := by
    intro x hx hy
    have hrel : σ.SameCycle q.out r.out := ((hcl q x).mp hx).trans ((hcl r x).mp hy).symm
    have he : Quotient.mk (SameCycle.setoid σ) q.out = Quotient.mk (SameCycle.setoid σ) r.out :=
      Quotient.sound hrel
    rw [Quotient.out_eq,Quotient.out_eq] at he
    exact hqr he
  have hn : raw.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_,?_⟩
    · intro b hb
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
      exact canonical_nodup a hg σ q.out
    · have hls : ls.Nodup := Finset.nodup_toList _
      exact List.pairwise_map.mpr (hls.imp (fun h => hcldis _ _ h))
  have hcover : ∀ x : α, x ∈ raw.flatten := by
    intro x
    let q : Q := Quotient.mk _ x
    have hqx : σ.SameCycle q.out x := Quotient.exact (Quotient.out_eq q)
    exact List.mem_flatten.mpr ⟨cl q,List.mem_map.mpr ⟨q,by simp [ls],rfl⟩,(hcl q x).mpr hqx⟩
  have hcanon : ∀ b ∈ raw, b ≠ [] ∧ Canonical a b := by
    intro b hb
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hb
    have he : q.out ∈ cl q := (hcl q _).mpr SameCycle.rfl
    exact ⟨fun h => List.not_mem_nil (h ▸ he),(canonicalCycle_spec a hg σ q.out).2⟩
  let bs := raw.mergeSort (fun b c => decide (mean a b ≤ mean a c))
  have hbperm : bs.Perm raw := List.mergeSort_perm _ _
  have hbnd : bs.flatten.Nodup := hbperm.flatten.nodup_iff.mpr hn
  have hbcover (x : α) : x ∈ bs.flatten := hbperm.flatten.mem_iff.mpr (hcover x)
  have hbcanon (b : List α) (hb : b ∈ bs) : b ≠ [] ∧ Canonical a b :=
    hcanon b (hbperm.mem_iff.mp hb)
  have hsorted : bs.Pairwise (fun b c => mean a b ≤ mean a c) := by
    have ht : ∀ b c d : List α, decide (mean a b ≤ mean a c) = true →
        decide (mean a c ≤ mean a d) = true → decide (mean a b ≤ mean a d) = true := by
      intro b c d h₁ h₂
      simp only [decide_eq_true_eq] at *
      exact h₁.trans h₂
    have htotal : ∀ b c : List α, (decide (mean a b ≤ mean a c) || decide (mean a c ≤ mean a b)) = true := by
      intro b c
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact le_total _ _
    simpa only [decide_eq_true_eq] using List.pairwise_mergeSort ht htotal raw
  have hstrict : bs.Pairwise (fun b c => mean a b < mean a c) :=
    (hsorted.and (List.nodup_flatten.mp hbnd).2).imp_of_mem
      (fun hb hc h => lt_of_le_of_ne h.1 (hg _ _ ((List.nodup_flatten.mp hbnd).1 _ hb)
        ((List.nodup_flatten.mp hbnd).1 _ hc) (hbcanon _ hb).1 (hbcanon _ hc).1 h.2))
  refine ⟨bs,⟨hbnd,hbcover,hbcanon,hstrict⟩,?_⟩
  ext x
  obtain ⟨b,hb,hx⟩ := List.mem_flatten.mp (hbcover x)
  rw [permOfBlocks_apply bs (List.nodup_flatten.mp hbnd).2 b hb x hx]
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp (hbperm.mem_iff.mp hb)
  exact canonical_apply a hg σ q.out x hx

/-- The finite cycle/chord block correspondence is bijective. -/
noncomputable def orderedEquiv (a : α → ℝ) (hg : GenericMeans a) :
    {bs : List (List α) // Ordered a bs} ≃ Perm α :=
  Equiv.ofBijective (fun bs => permOfBlocks bs.val)
    ⟨fun b c h => Subtype.ext (ordered_injective a hg _ _ b.prop c.prop h),
      fun σ => by obtain ⟨bs,hb,hs⟩ := ordered_exists a hg σ; exact ⟨⟨bs,hb⟩,hs⟩⟩

end BlockCycles

