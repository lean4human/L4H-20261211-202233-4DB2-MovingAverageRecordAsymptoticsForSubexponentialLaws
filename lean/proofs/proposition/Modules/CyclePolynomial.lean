import Mathlib

namespace CyclePolynomial

open Equiv Equiv.Perm
open scoped BigOperators

/-- Number of cycles including singleton cycles, as the cardinality of the orbit quotient. -/
noncomputable def count {α : Type*} (σ : Perm α) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid σ))

private theorem pow_sameCycle {α β : Type*} [Finite α]
    {σ : Perm α} {τ : Perm β} (f : α → β)
    (hf : ∀ x, τ.SameCycle (f x) (f (σ x))) {x y : α} (h : σ.SameCycle x y) :
    τ.SameCycle (f x) (f y) := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact SameCycle.rfl
  | succ k ih =>
    rw [pow_succ', mul_apply]
    exact ih.trans (hf _)

/-- The extra label is inserted immediately before p, rather than in a new cycle. -/
def inserted {α : Type*} [DecidableEq α] (σ : Perm α) (p : α) : Perm (Option α) :=
  swap none (some p) * σ.optionCongr

private theorem inserted_none {α : Type*} [DecidableEq α] (σ : Perm α) (p : α) :
    inserted σ p none = some p := by simp [inserted]

private theorem inserted_some {α : Type*} [DecidableEq α] (σ : Perm α) (p x : α) :
    inserted σ p (some x) = if σ x = p then none else some (σ x) := by
  by_cases h : σ x = p
  · simp [inserted,h]
  · simp [inserted,h,swap_apply_def]

/-- Inserting a vertex into an old cycle preserves the cycle relation among old labels. -/
theorem inserted_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (σ : Perm α) (p x y : α) :
    (inserted σ p).SameCycle (some x) (some y) ↔ σ.SameCycle x y := by
  constructor
  · intro h
    let f : Option α → α := fun a => a.getD p
    have hf (a : Option α) : σ.SameCycle (f a) (f (inserted σ p a)) := by
      cases a with
      | none =>
        rw [inserted_none]
        exact SameCycle.rfl
      | some a =>
        rw [inserted_some]
        by_cases he : σ a = p
        · rw [ite_eq_left he]
          change σ.SameCycle a p
          rw [← he]
          exact SameCycle.rfl.apply_right
        · rw [ite_eq_right he]
          exact SameCycle.rfl.apply_right
    exact pow_sameCycle f hf h
  · refine pow_sameCycle some (fun a => ?_)
    have hr : (inserted σ p).SameCycle (some a) (inserted σ p (some a)) := SameCycle.rfl.apply_right
    by_cases he : σ a = p
    · rw [inserted_some,ite_eq_left he] at hr
      rw [he]
      exact (inserted_none σ p) ▸ hr.apply_right
    · rw [inserted_some,ite_eq_right he] at hr
      exact hr

private noncomputable def orbitMap {α β : Type*} {σ : Perm α} {τ : Perm β} (f : α → β)
    (hf : ∀ x y, σ.SameCycle x y ↔ τ.SameCycle (f x) (f y)) :
    Quotient (SameCycle.setoid σ) ↪ Quotient (SameCycle.setoid τ) where
  toFun := Quotient.map' f (fun x y h => (hf x y).mp h)
  inj' := by
    intro a b
    refine Quotient.inductionOn a (fun x => ?_)
    refine Quotient.inductionOn b (fun y => ?_)
    intro he
    exact Quotient.sound ((hf x y).mpr (Quotient.exact he))

/-- Insertion at an old vertex preserves the number of cycles. -/
theorem count_inserted {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (p : α) :
    count (inserted σ p) = count σ := by
  let e := orbitMap (σ := σ) (τ := inserted σ p) some (fun x y => (inserted_sameCycle σ p x y).symm)
  have hs : Function.Surjective e := by
    intro z
    refine Quotient.inductionOn z (fun a => ?_)
    cases a with
    | none =>
      refine ⟨Quotient.mk _ p,?_⟩
      change Quotient.mk _ (some p) = Quotient.mk _ none
      apply Quotient.sound
      have h : (inserted σ p).SameCycle none (some p) := by
        rw [← inserted_none]
        exact SameCycle.rfl.apply_right
      exact h.symm
    | some a => exact ⟨Quotient.mk _ a,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨e.injective,hs⟩)).symm

private theorem optionCongr_some_sameCycle {α : Type*} [Finite α]
    (σ : Perm α) (x y : α) :
    SameCycle σ.optionCongr (some x) (some y) ↔ σ.SameCycle x y := by
  constructor
  · intro h
    let f : Option α → α := fun a => a.getD x
    have hf (a : Option α) : σ.SameCycle (f a) (f (σ.optionCongr a)) := by
      cases a
      · exact SameCycle.rfl
      · exact SameCycle.rfl.apply_right
    exact pow_sameCycle f hf h
  · exact pow_sameCycle some (fun a => SameCycle.rfl.apply_right)

/-- Adding a new fixed vertex adds exactly one singleton cycle. -/
theorem count_optionCongr {α : Type*} [Finite α] (σ : Perm α) :
    count σ.optionCongr = count σ + 1 := by
  let e := orbitMap (σ := σ) (τ := σ.optionCongr) some
    (fun x y => (optionCongr_some_sameCycle σ x y).symm)
  let f : Option (Quotient (SameCycle.setoid σ)) → Quotient (SameCycle.setoid σ.optionCongr) :=
    fun a => a.elim (Quotient.mk _ none) e
  have hi : Function.Injective f := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        exfalso
        revert h
        refine Quotient.inductionOn b (fun x hx => ?_)
        change Quotient.mk _ none = Quotient.mk _ (some x) at hx
        have hh : SameCycle σ.optionCongr none (some x) := Quotient.exact hx
        exact Option.some_ne_none _ (hh.eq_of_left rfl).symm
    | some a =>
      cases b with
      | none =>
        exfalso
        revert h
        refine Quotient.inductionOn a (fun x hx => ?_)
        change Quotient.mk _ (some x) = Quotient.mk _ none at hx
        have hh : SameCycle σ.optionCongr (some x) none := Quotient.exact hx
        exact Option.some_ne_none _ (hh.eq_of_right rfl)
      | some b => exact congrArg some (e.injective h)
  have hs : Function.Surjective f := by
    intro z
    refine Quotient.inductionOn z (fun a => ?_)
    cases a with
    | none => exact ⟨none,rfl⟩
    | some x => exact ⟨some (Quotient.mk _ x),rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  have : Finite (Quotient (SameCycle.setoid σ)) :=
    Finite.of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective
  let : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

/-- Relabeling a permutation does not change its cycle count. -/
theorem count_congr {α β : Type*} [Finite α] [Finite β] (e : α ≃ β) (σ : Perm α) :
    count (e.permCongr σ) = count σ := by
  have hf (x : α) : (e.permCongr σ).SameCycle (e x) (e (σ x)) := by
    rw [← show (e.permCongr σ) (e x) = e (σ x) by simp [Equiv.permCongr_apply]]
    exact SameCycle.rfl.apply_right
  have hg (x : β) : σ.SameCycle (e.symm x) (e.symm ((e.permCongr σ) x)) := by
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact SameCycle.rfl.apply_right
  have h (x y : α) : σ.SameCycle x y ↔ (e.permCongr σ).SameCycle (e x) (e y) := by
    constructor
    · exact pow_sameCycle e hf
    · intro h
      simpa using pow_sameCycle e.symm hg h
  exact (Nat.card_congr (Quotient.congr e h)).symm

/-- Weighted sum of permutations of n labels, by their total number of cycles. -/
noncomputable def polynomial (t : ℝ) (n : ℕ) : ℝ :=
  ∑ σ : Perm (Fin n), t ^ count σ

theorem polynomial_succ (t : ℝ) (n : ℕ) :
    polynomial t (n+1) = (t+n) * polynomial t n := by
  unfold polynomial
  rw [Fintype.sum_equiv ((finSuccEquiv n).permCongr) _ (fun σ => t ^ count σ)
    (fun σ => by rw [count_congr])]
  rw [Fintype.sum_equiv decomposeOption _ (fun pair => t ^ count (decomposeOption.symm pair))
    (fun σ => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  have h (p : Option (Fin n)) : (∑ σ : Perm (Fin n), t ^ count (decomposeOption.symm (p,σ))) =
      (if p = none then t else 1) * ∑ σ : Perm (Fin n), t ^ count σ := by
    cases p with
    | none =>
      simp only [decomposeOption_symm_apply, swap_self, ← Equiv.Perm.one_def, one_mul, count_optionCongr, ite_true, pow_succ]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun σ _ => mul_comm _ _)
    | some p =>
      simp only [Option.some_ne_none, ite_false, one_mul]
      apply Finset.sum_congr rfl
      intro σ _
      change t ^ count (inserted σ p) = t ^ count σ
      rw [count_inserted]
  simp_rw [h]
  rw [Fintype.sum_option]
  simp [Finset.sum_const, nsmul_eq_mul, add_mul]

theorem polynomial_zero (t : ℝ) : polynomial t 0 = 1 := by
  have h (σ : Perm (Fin 0)) : count σ = 0 := by
    unfold count
    have : IsEmpty (Quotient (SameCycle.setoid σ)) := ⟨fun q =>
      Quotient.inductionOn q (fun x => x.elim0)⟩
    simp
  simp [polynomial,h]

/-- The classical cycle enumerator, including all fixed-point cycles. -/
theorem polynomial_eq_prod (t : ℝ) (n : ℕ) :
    polynomial t n = ∏ k ∈ Finset.range n, (t+k) := by
  induction n with
  | zero => simp [polynomial_zero]
  | succ n ih =>
    rw [polynomial_succ, ih, Finset.prod_range_succ, mul_comm]

/-- For symmetric continuous increments, the normalized cycle weight at 1/2 is the
central binomial coefficient divided by 4^n. -/
theorem half_normalized (n : ℕ) :
    polynomial (1/2) n / (n.factorial : ℝ) = (n.centralBinom : ℝ) / (4 : ℝ)^n := by
  induction n with
  | zero => norm_num [polynomial_zero]
  | succ n ih =>
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ)^n ≠ 0 := by positivity
    have hc : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) =
        2 * (2*(n:ℝ)+1) * (n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [polynomial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have he : polynomial (1/2) n = ((n.centralBinom : ℝ) / (4 : ℝ)^n) * n.factorial :=
      (div_eq_iff hn).mp ih
    rw [he]
    field_simp
    nlinarith [hc]

end CyclePolynomial
