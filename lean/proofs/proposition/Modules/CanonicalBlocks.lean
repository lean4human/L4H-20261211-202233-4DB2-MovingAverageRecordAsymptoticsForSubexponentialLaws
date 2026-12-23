import CenteredCycle
import BlockCycleCount

namespace BlockCycles

open scoped BigOperators

variable {α : Type*}

/-- Arithmetic mean of a finite word of labels. -/
noncomputable def mean (a : α → ℝ) (l : List α) : ℝ :=
  (l.map a).sum / l.length

/-- A block is canonical if every proper nonempty prefix has strictly positive
sum after centering all increments by the block mean. -/
def Canonical (a : α → ℝ) (l : List α) : Prop :=
  ∀ k : ℕ, 0 < k → k < l.length →
    (k:ℝ)*mean a l < ((l.take k).map a).sum

/-- Center the cyclic sequence belonging to a nonempty word. -/
noncomputable def centered (a : α → ℝ) (l : List α) [NeZero l.length] :
    ZMod l.length → ℝ :=
  fun i => a (l.get ⟨i.val,ZMod.val_lt i⟩) - mean a l

private theorem mean_rotate (a : α → ℝ) (l : List α) (s : ℕ) :
    mean a (l.rotate s) = mean a l := by
  unfold mean
  rw [List.length_rotate, ((List.rotate_perm l s).map a).sum_eq]

private theorem sum_prefix_weight (a : α → ℝ) (l : List α) [NeZero l.length]
    (s : ℕ) (k : ℕ) (hk : k ≤ l.length) :
    (∑ d ∈ Finset.range k, a (l.get ⟨(((s+d : ℕ) : ZMod l.length)).val,ZMod.val_lt _⟩)) =
      (((l.rotate s).take k).map a).sum := by
  have hlen : (((l.rotate s).take k).map a).length = k := by
    rw [List.length_map,List.length_take,List.length_rotate,min_eq_left hk]
  conv_rhs =>
    rw [← List.ofFn_get (((l.rotate s).take k).map a),List.sum_ofFn]
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_equiv (Fin.castOrderIso hlen).toEquiv
  · simp
  · intro i _
    rw [List.get_eq_getElem,List.getElem_map,List.getElem_take,List.getElem_rotate]
    congr 1
    change l.get ⟨_,_⟩ = l.get ⟨_,_⟩
    congr 1
    apply Fin.ext
    change (i.val+s) % l.length = ((s+i.val : ℕ) : ZMod l.length).val
    rw [ZMod.val_natCast,add_comm]

theorem centered_prefix (a : α → ℝ) (l : List α) [NeZero l.length]
    (s : ZMod l.length) (k : ℕ) (hk : k ≤ l.length) :
    CenteredCycle.prefixSum (centered a l) s k =
      (((l.rotate s.val).take k).map a).sum - (k : ℝ)*mean a l := by
  unfold CenteredCycle.prefixSum centered
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  congr 1
  rw [← sum_prefix_weight a l s.val k hk]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.cast_add,ZMod.natCast_zmod_val]

theorem centered_zero (a : α → ℝ) (l : List α) [NeZero l.length] :
    CenteredCycle.prefixSum (centered a l) 0 l.length = 0 := by
  rw [centered_prefix a l 0 l.length le_rfl,ZMod.val_zero,List.rotate_zero,List.take_length]
  unfold mean
  have hn : (l.length:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l.length
  field_simp
  ring

theorem canonical_rotate_iff (a : α → ℝ) (l : List α) [NeZero l.length]
    (s : ZMod l.length) :
    Canonical a (l.rotate s.val) ↔ CenteredCycle.PositivePrefixes (centered a l) s := by
  unfold Canonical CenteredCycle.PositivePrefixes
  rw [List.length_rotate,mean_rotate]
  constructor <;> intro h k hk hkn
  · rw [centered_prefix a l s k hkn.le]
    exact sub_pos.mpr (h k hk hkn)
  · have he := h k hk hkn
    rw [centered_prefix a l s k hkn.le] at he
    exact sub_pos.mp he

/-- A cyclic word with distinct centered heights has exactly one canonical
representative among its rotations (as a list, rather than as a starting index). -/
theorem existsUnique_canonical_rotation (a : α → ℝ) (l : List α) [NeZero l.length]
    (hinj : Function.Injective (CenteredCycle.height (centered a l))) :
    ∃! w : List α, l ~r w ∧ Canonical a w := by
  obtain ⟨s,hs,hu⟩ := CenteredCycle.existsUnique_positivePrefixes (centered a l)
    (centered_zero a l) hinj
  refine ⟨l.rotate s.val,⟨⟨s.val,rfl⟩,(canonical_rotate_iff a l s).mpr hs⟩,?_⟩
  rintro w ⟨hw,hgood⟩
  obtain ⟨k,rfl⟩ := hw
  let t : ZMod l.length := (k : ZMod l.length)
  have he : l.rotate t.val = l.rotate k := by
    rw [ZMod.val_natCast,List.rotate_mod]
  rw [← he] at hgood ⊢
  rw [hu t ((canonical_rotate_iff a l t).mp hgood)]

/-- Genericity of label weights: distinct disjoint nonempty groups have distinct means. -/
def GenericMeans (a : α → ℝ) : Prop :=
  ∀ u v : List α, u.Nodup → v.Nodup → u ≠ [] → v ≠ [] → u.Disjoint v →
    mean a u ≠ mean a v

private theorem equal_mean_of_prefix (a : α → ℝ) (l : List α) {k : ℕ}
    (hk : 0 < k) (hkn : k < l.length) (he : (((l.take k).map a).sum) = (k:ℝ)*mean a l) :
    mean a (l.take k) = mean a (l.drop k) := by
  have htake : (l.take k).length = k := by rw [List.length_take,min_eq_left hkn.le]
  have hdrop : (l.drop k).length = l.length-k := List.length_drop
  have ht : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd : ((l.length-k : ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : l.length-k ≠ 0)
  have hsplit : (((l.take k).map a).sum) + (((l.drop k).map a).sum) = (l.map a).sum := by
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  have hmean : (l.map a).sum = (l.length:ℝ)*mean a l := by
    unfold mean
    have hn : (l.length : ℝ) ≠ 0 := by exact_mod_cast (by omega : l.length ≠ 0)
    field_simp
  have hright : ((l.drop k).map a).sum = ((l.length-k : ℕ):ℝ)*mean a l := by
    rw [Nat.cast_sub hkn.le]
    linarith [hsplit]
  unfold mean
  rw [htake,hdrop,he,hright]
  field_simp

/-- Under generic disjoint-block means, centered cyclic heights are pairwise distinct. -/
theorem centered_height_injective (a : α → ℝ) (hg : GenericMeans a)
    (l : List α) [NeZero l.length] (hl : l.Nodup) :
    Function.Injective (CenteredCycle.height (centered a l)) := by
  have hlt (s t : ZMod l.length) (hst : s.val < t.val) :
      CenteredCycle.height (centered a l) s ≠ CenteredCycle.height (centered a l) t := by
    intro he
    let k := t.val-s.val
    have hk : 0 < k := by dsimp [k]; omega
    have hkn : k < l.length := by
      have ht := ZMod.val_lt t
      dsimp [k]
      omega
    have hst' : s+(k : ZMod l.length) = t := by
      dsimp [k]
      rw [Nat.cast_sub hst.le,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      ring
    have hz := CenteredCycle.prefix_eq_height_sub (centered a l) (centered_zero a l) s k
    rw [hst',he,sub_self,centered_prefix a l s k hkn.le] at hz
    let w := l.rotate s.val
    have hw : w.Nodup := (List.rotate_perm l s.val).nodup_iff.mpr hl
    have hwlen : w.length = l.length := List.length_rotate _ _
    have hsplit : (w.take k ++ w.drop k).Nodup := by rwa [List.take_append_drop]
    obtain ⟨hnd₁,hnd₂,hdis⟩ := List.nodup_append.mp hsplit
    have hne₁ : w.take k ≠ [] := by
      intro h
      have hh := congrArg List.length h
      rw [List.length_take,hwlen,min_eq_left hkn.le] at hh
      simp at hh
      omega
    have hne₂ : w.drop k ≠ [] := by
      intro h
      have hh := congrArg List.length h
      rw [List.length_drop,hwlen] at hh
      simp at hh
      omega
    apply hg _ _ hnd₁ hnd₂ hne₁ hne₂ (fun x hx hy => hdis x hx x hy rfl)
    apply equal_mean_of_prefix a w hk (by rwa [hwlen])
    rw [show mean a w = mean a l from mean_rotate a l s.val]
    exact sub_eq_zero.mp hz
  intro s t h
  by_contra he
  have hv : s.val ≠ t.val := fun hv => he (ZMod.val_injective _ hv)
  rcases lt_or_gt_of_ne hv with ht | ht
  · exact hlt s t ht h
  · exact hlt t s ht h.symm

/-- With generic label weights, every nonempty nodup word has exactly one
canonical rotation. -/
theorem existsUnique_canonical_of_generic (a : α → ℝ) (hg : GenericMeans a)
    (l : List α) [NeZero l.length] (hl : l.Nodup) :
    ∃! w : List α, l ~r w ∧ Canonical a w :=
  existsUnique_canonical_rotation a l (centered_height_injective a hg l hl)

end BlockCycles

