import TopWindowError
import MaxGapLimit

open MeasureTheory Set Filter
open scoped ENNReal BigOperators

namespace CyclicWindowCount

variable {n p : ℕ} [NeZero n]

theorem good_of_large_gap (hpn : p ≤ n) (x : Fin n → ℝ)
    (m : ZMod n) (b H : ℝ)
    (hpos : ∀ i, 0 ≤ x i)
    (hlarge : b < x ⟨m.val,ZMod.val_lt m⟩)
    (hgap : ∀ j : Fin n, j ≠ ⟨m.val,ZMod.val_lt m⟩ →
      x j + H < x ⟨m.val,ZMod.val_lt m⟩)
    (hexcess : ∀ i : ZMod n, b < windowScore p x i →
      ∃ j ∈ windowVertices p i,
        (∀ k ∈ windowVertices p i, x k ≤ x j) ∧ windowScore p x i - x j ≤ H) :
    Good p (windowScore p x) m := by
  intro i hi j hj
  let center : Fin n := ⟨m.val,ZMod.val_lt m⟩
  have hmi : center ∈ windowVertices p i := (mem_vertices_iff m i).2 hi
  have hmj : center ∉ windowVertices p j := fun h => hj ((mem_vertices_iff m j).1 h)
  have hlow : x center ≤ windowScore p x i := by
    rw [score_eq_vertexSum hpn]
    exact HeavyWindow.leader_le_of_nonneg x _ hmi (fun k _ => hpos k)
  apply lt_of_lt_of_le _ hlow
  by_cases hb : b < windowScore p x j
  · obtain ⟨k,hk,_,he⟩ := hexcess j hb
    have hne : k ≠ center := fun h => hmj (h ▸ hk)
    linarith [hgap k hne]
  · exact (le_of_not_gt hb).trans_lt hlarge

theorem no_small_gap {n : ℕ} (x : Fin (n+2) → ℝ)
    (m : ZMod (n+2)) (hm : x ∈ strictLeader m)
    (H : ℝ) (hgap : x ∉ TailResidual.smallMaxGap H) :
    ∀ j : Fin (n+2), j ≠ ⟨m.val,ZMod.val_lt m⟩ →
      x j + H < x ⟨m.val,ZMod.val_lt m⟩ := by
  let center : Fin (n+2) := ⟨m.val,ZMod.val_lt m⟩
  have hstrict : x ∈ TailResidual.strictMaxAt center := by
    intro i hi
    have he : ((i.val : ZMod (n+2))).val = i.val := ZMod.val_natCast_of_lt i.isLt
    have hne : (i.val : ZMod (n+2)) ≠ m := by
      intro h
      apply hi
      apply Fin.ext
      exact he.symm.trans (congrArg ZMod.val h)
    simpa only [he] using hm (i.val : ZMod (n+2)) hne
  intro j hj
  by_contra! h
  exact hgap (mem_iUnion.mpr ⟨center,hstrict,j,hj,h⟩)

theorem large_of_not_all_below {n : ℕ} (x : Fin (n+2) → ℝ)
    (m : ZMod (n+2)) (hm : x ∈ strictLeader m) (b : ℝ)
    (hb : x ∉ Set.pi univ (fun _ => Iic b)) :
    b < x ⟨m.val,ZMod.val_lt m⟩ := by
  by_contra! h
  apply hb
  intro i _
  have he : ((i.val : ZMod (n+2))).val = i.val := ZMod.val_natCast_of_lt i.isLt
  by_cases hi : (i.val : ZMod (n+2)) = m
  · have hc : i = (⟨m.val,ZMod.val_lt m⟩ : Fin (n+2)) :=
      Fin.ext (he.symm.trans (congrArg ZMod.val hi))
    exact hc ▸ h
  · exact (show x i < x ⟨m.val,ZMod.val_lt m⟩ from by simpa only [he] using hm _ hi).le.trans h

end CyclicWindowCount

