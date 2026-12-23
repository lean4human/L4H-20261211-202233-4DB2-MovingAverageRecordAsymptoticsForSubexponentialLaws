import Mathlib

namespace HeavyWindow

open Finset
open scoped BigOperators

/-- If a window avoids the largest coordinate, a bound on its excess over its
largest constituent controls the whole window. -/
theorem window_lt_of_threshold {ι : Type*} [DecidableEq ι]
    (sample : ι → ℝ) (window : Finset ι) (leader : ι) (threshold margin : ℝ)
    (hn : window.Nonempty) (ht : threshold < sample leader)
    (hgap : ∀ j ∈ window, sample j + margin < sample leader)
    (hexcess : threshold < ∑ j ∈ window, sample j →
      ∀ j ∈ window, (∀ k ∈ window, sample k ≤ sample j) →
        (∑ k ∈ window, sample k) - sample j ≤ margin) :
    (∑ j ∈ window, sample j) < sample leader := by
  by_cases h : threshold < ∑ j ∈ window, sample j
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image window sample hn
    linarith [hgap j hj, hexcess h j hj hmax]
  · exact (le_of_not_gt h).trans_lt ht

theorem leader_le_of_nonneg {ι : Type*} [DecidableEq ι] (sample : ι → ℝ)
    (window : Finset ι) {leader : ι} (hlead : leader ∈ window)
    (hpositive : ∀ j ∈ window, 0 ≤ sample j) :
    sample leader ≤ ∑ j ∈ window, sample j :=
  Finset.single_le_sum hpositive hlead

theorem bad_window_cases {ι : Type*} [DecidableEq ι]
    (sample : ι → ℝ) (window : Finset ι) (threshold margin : ℝ)
    (hn : window.Nonempty) (ht : threshold < ∑ j ∈ window, sample j)
    (hbad : ∀ j ∈ window, (∀ k ∈ window, sample k ≤ sample j) →
      margin < (∑ k ∈ window, sample k) - sample j) :
    (threshold < (∑ j ∈ window, sample j) ∧ ∀ j ∈ window, sample j ≤ threshold) ∨
      ∃ j ∈ window, threshold < sample j ∧
        margin < ∑ k ∈ window.erase j, sample k := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image window sample hn
  by_cases h : threshold < sample j
  · right
    refine ⟨j,hj,h,?_⟩
    have he := Finset.sum_erase_add window sample hj
    linarith [hbad j hj hmax]
  · exact Or.inl ⟨ht, fun k hk => (hmax k hk).trans (le_of_not_gt h)⟩

end HeavyWindow

