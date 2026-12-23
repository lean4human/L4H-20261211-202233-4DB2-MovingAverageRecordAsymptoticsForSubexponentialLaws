import Mathlib

open scoped BigOperators

namespace MovingWindowAmplitude

noncomputable def mass (j : ℕ) : ℝ :=
  (Nat.centralBinom j : ℝ) / (4:ℝ)^j

theorem recurrence (j : ℕ) :
    (2*(j:ℝ)+2) * mass (j+1) = (2*(j:ℝ)+1) * mass j := by
  unfold mass
  have h : ((j:ℝ)+1) * ((j+1).centralBinom:ℝ) =
      2 * (2*(j:ℝ)+1) * (j.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [pow_succ]
  have h4 : (4:ℝ)^j ≠ 0 := by positivity
  field_simp
  nlinarith [h]

theorem sum_mass (p : ℕ) :
    (∑ j ∈ Finset.range (p+1), mass j) = (2*(p:ℝ)+1) * mass p := by
  induction p with
  | zero => simp [mass]
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    linarith [recurrence p]

theorem factorial_amplitude (p : ℕ) :
    (∑ j ∈ Finset.range (p+1), mass j) =
      ((2*p+1).factorial:ℝ) / ((4:ℝ)^p * (p.factorial:ℝ)^2) := by
  rw [sum_mass, mass]
  have h : ((p.centralBinom:ℝ) * (p.factorial:ℝ) * (p.factorial:ℝ)) =
      ((2*p).factorial:ℝ) := by
    have hn := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2*p by omega)
    have he : 2*p-p=p := by omega
    rw [he] at hn
    exact_mod_cast hn
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  nlinarith [h]

end MovingWindowAmplitude


