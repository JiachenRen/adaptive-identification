import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Energy
open Finset
variable {G : Type}

/-- At the second maximum, a large low-overlap subfamily would give
a coordinate of large minority by projection and the entropy test.
This implication only requires that test on the particular low set. -/
theorem large (S : Finset G) (q s : G → ℝ) (A : ℝ) (pos : 0 < A)
    (slope : ∀ g ∈ S, A*s g ≤ 16*q g)
    (low : Finset G) (mem : ∀ g, g ∈ low ↔ g ∈ S ∧ 2048*q g < S.card)
    (patterns : S.card ≤ 2*low.card →
        ∃ u : ℝ, (low.card : ℝ) ≤ A*u ∧ ∃ g ∈ low, u ≤ 64*s g) :
    2*low.card < S.card := by
  by_contra! le
  obtain ⟨u,count,g,hg,minor⟩ := patterns le
  obtain ⟨gs,small⟩ := (mem g).mp hg
  have cap : (S.card : ℝ) ≤ 2*(low.card : ℝ) := by exact_mod_cast le
  nlinarith [mul_le_mul_of_nonneg_left minor pos.le,slope g gs]

/-- Normalize the energy just on S, so adding further terms can only help. -/
theorem energy [DecidableEq G] (S low : Finset G) (q : G → ℝ)
    (mem : ∀ g, g ∈ low ↔ g ∈ S ∧ 2048*q g < S.card)
    (few : 2*low.card < S.card) :
    (S.card : ℝ)^3 ≤ (2*2048^2) * ∑ g ∈ S, (q g)^2 := by
  have sub : low ⊆ S := fun g h => ((mem g).mp h).1
  have big : (S.card : ℝ) ≤ 2*((S \ low).card : ℝ) := by
    have eq := card_sdiff_add_card_eq_card sub
    exact_mod_cast (show S.card ≤ 2*(S \ low).card by omega)
  have line (g) (hg : g ∈ S \ low) : (S.card : ℝ)^2 ≤ 2048^2*(q g)^2 := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hg
    have h : (S.card : ℝ) ≤ 2048*q g := le_of_not_gt (fun h => hn ((mem g).mpr ⟨hs,h⟩))
    nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ S.card by exact_mod_cast Nat.zero_le _),
      sq_nonneg (2048*q g - S.card)]
  have sumsq := sum_le_sum line
  rw [sum_const,nsmul_eq_mul,← mul_sum] at sumsq
  have rest : (∑ g ∈ S \ low, q g ^ 2) ≤ ∑ g ∈ S, q g ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg (S.card : ℝ))]

/-- Sum the prefix-code inequalities over disjoint row bases. The term h
is the logarithm of the number of oriented columns on the remainder.
cost i j counts minority positions in basis i for representative j. -/
theorem repeated {I J : Type} (rows : Finset I) (cols : Finset J)
    (L h m : ℝ) (pos : 0 ≤ L) (nonempty : 0 < (cols.card : ℝ))
    (cost : I → J → ℝ)
    (code : ∀ i ∈ rows, (cols.card : ℝ)*(h-2) ≤ L*∑ j ∈ cols, cost i j)
    (budget : ∀ j ∈ cols, ∑ i ∈ rows, cost i j ≤ m) :
    (rows.card : ℝ)*(h-2) ≤ L*m := by
  have left := sum_le_sum code
  have right := sum_le_sum budget
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at left
  rw [sum_const,nsmul_eq_mul] at right
  apply le_of_mul_le_mul_left _ nonempty
  nlinarith [mul_le_mul_of_nonneg_left right pos]

end Energy
