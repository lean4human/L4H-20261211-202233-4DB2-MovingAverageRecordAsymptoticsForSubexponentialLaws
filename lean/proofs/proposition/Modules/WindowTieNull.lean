import WindowBridge
import CoordinateFibers

/- Depends on WindowBridge for cyclic index geometry and CoordinateFibers for the
   atomless finite sum argument. -/

namespace CyclicWindowCount

open MeasureTheory Set
open scoped BigOperators ENNReal

variable {n p : ℕ} [NeZero n]

/-- Window's unordered set of vertices, in the original finite index type. -/
def windowVertices (p : ℕ) (i : ZMod n) : Finset (Fin n) :=
  (Finset.range p).image (fun d : ℕ => ⟨(i-(d : ZMod n)).val,ZMod.val_lt _⟩)

theorem score_eq_vertexSum (hpn : p ≤ n) (x : Fin n → ℝ) (i : ZMod n) :
    windowScore p x i = ∑ j ∈ windowVertices p i, x j := by
  unfold windowScore windowVertices
  rw [Finset.sum_image]
  intro d hd e he h
  have hd' : d < n := (Finset.mem_range.mp hd).trans_le hpn
  have he' : e < n := (Finset.mem_range.mp he).trans_le hpn
  have hv := congrArg Fin.val h
  have heq := ZMod.val_injective n hv
  have hc : (d : ZMod n) = (e : ZMod n) := by exact sub_right_inj.mp heq
  have hm := congrArg ZMod.val hc
  rwa [ZMod.val_natCast_of_lt hd', ZMod.val_natCast_of_lt he'] at hm

theorem mem_vertices_iff (m i : ZMod n) :
    (⟨m.val,ZMod.val_lt m⟩ : Fin n) ∈ windowVertices p i ↔ i ∈ block p m := by
  rw [mem_block_iff_contains]
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := Finset.mem_image.mp h
    exact ⟨d, Finset.mem_range.mp hd, ZMod.val_injective n (congrArg Fin.val he)⟩
  · rintro ⟨d,hd,h⟩
    exact Finset.mem_image.mpr ⟨d,Finset.mem_range.mpr hd,Fin.ext (congrArg ZMod.val h)⟩

/-- A cyclic window with distinct endpoint has almost surely unequal score. -/
theorem windowScore_pair_null (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hp : 0 < p) (hpn : 2*p-1 ≤ n) {i j : ZMod n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => μ)
      {x | windowScore p x i = windowScore p x j} = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hp' : p ≤ m+1 := by omega
  have hself (k : ZMod (m+1)) : k ∈ block p k := by
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hp,by simp⟩
  have hsum : {x : Fin (m+1) → ℝ | windowScore p x i = windowScore p x j} =
      {x | (∑ k ∈ windowVertices p i, x k) = ∑ k ∈ windowVertices p j, x k} := by
    ext x
    simp only [mem_ofPred_eq, score_eq_vertexSum hp']
  rw [hsum]
  rcases exclusive_endpoint hpn hp hij with h | h
  · have hswap :
        {x : Fin (m+1) → ℝ | (∑ k ∈ windowVertices p i, x k) = ∑ k ∈ windowVertices p j, x k} =
        {x | (∑ k ∈ windowVertices p j, x k) = ∑ k ∈ windowVertices p i, x k} := by
      ext x
      exact eq_comm
    rw [hswap]
    exact CoordinateFibers.distinct_sums_null μ _ _ ⟨j.val,ZMod.val_lt j⟩
      ((mem_vertices_iff j j).mpr (hself j)) (fun hh => h ((mem_vertices_iff j i).mp hh))
  · exact CoordinateFibers.distinct_sums_null μ _ _ ⟨i.val,ZMod.val_lt i⟩
      ((mem_vertices_iff i i).mpr (hself i)) (fun hh => h ((mem_vertices_iff i j).mp hh))

/-- Almost surely the cyclic scores are pairwise distinct. -/
theorem ae_windowScore_injective (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hp : 0 < p) (hpn : 2*p-1 ≤ n) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), Function.Injective (windowScore p x) := by
  have h (i j : ZMod n) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ),
      windowScore p x i = windowScore p x j → i = j := by
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ _ => hij)
    · simpa only [hij,imp_false,ae_iff,not_not] using windowScore_pair_null μ hp hpn hij
  simpa only [Function.Injective,ae_all_iff] using h

end CyclicWindowCount

