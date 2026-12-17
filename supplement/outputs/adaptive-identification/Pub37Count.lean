import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ListCount
open Finset
variable {A X I : Type} [DecidableEq A]

/-- An oriented question has one of two polarities. The chosen representative
need not itself be a supplied column. -/
theorem orientations (U C : Finset A) (flip : A → A)
    (h : ∀ a ∈ U, a ∈ C ∨ ∃ b ∈ C, flip b = a) :
    U.card ≤ 2*C.card := by
  have sub : U ⊆ C ∪ C.image flip := by
    intro a ha
    exact mem_union.mpr ((h a ha).imp_right (fun hb => mem_image.mpr hb))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have : (C.image flip).card ≤ C.card := card_image_le
  omega

/-- Count the full choice of alphabet as well as each ordered string.
The same count applies before or after conditioning on affine dimension. -/
theorem alphabet [Fintype A] (n K : ℕ) (S : Finset X) (word : X → Fin n → A)
    (enc : Set.InjOn word ↑S)
    (bound : ∀ x ∈ S, (univ.image (word x)).card ≤ K) :
    S.card ≤ 2^Fintype.card A * K^n := by
  classical
  let pool := (univ : Finset A).powerset.filter (fun a => a.card ≤ K)
  let W := fun a : Finset A => (univ : Finset (Fin n → ↥a)).image
    (fun f i => (f i).val)
  have cover : S.image word ⊆ pool.biUnion W := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    let a := univ.image (word x)
    have ha : a ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),bound x hx⟩
    refine mem_biUnion.mpr ⟨a,ha,mem_image.mpr ?_⟩
    exact ⟨fun i => ⟨word x i,mem_image_of_mem _ (mem_univ i)⟩,mem_univ _,rfl⟩
  have words (a) (ha : a ∈ pool) : (W a).card ≤ K^n := by
    have h : a.card ≤ K := (mem_filter.mp ha).2
    refine card_image_le.trans ?_
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left h n
  have sets : pool.card ≤ 2^Fintype.card A := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    simp
  calc
    S.card = (S.image word).card := (card_image_of_injOn enc).symm
    _ ≤ (pool.biUnion W).card := card_le_card cover
    _ ≤ ∑ a ∈ pool, (W a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ pool, K^n := sum_le_sum words
    _ = pool.card * K^n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ sets

/-- Finite support version of the final probabilistic choice. All bad
events are excluded by the same seed. -/
theorem avoid [Fintype X] (events : Finset I) (bad : I → Finset X)
    (small : ∑ i ∈ events, (bad i).card < Fintype.card X) :
    ∃ x : X, ∀ i ∈ events, x ∉ bad i := by
  classical
  by_contra! fail
  have cover : univ ⊆ events.biUnion bad := fun x _ => mem_biUnion.mpr (fail x)
  exact (not_lt_of_ge ((show Fintype.card X ≤ (events.biUnion bad).card by
    simpa using card_le_card cover).trans card_biUnion_le)) small

/-- Drop the affine-dimension correction only for a legal linear budget. -/
theorem cost (p D d b c t : ℝ) (hp : p ≤ 1) (hd : D ≤ d) :
    t+c+D-d+b-1-p*D ≤ t+c+b-1-p*d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hd)]

/-- From the repeated bases inequality and the color property to the
quadratic minority bound. k counts the allowed greedy steps. -/
theorem quadratic (R L r u t T k ν m a : ℝ) (hR : 0 < R) (hL : 0 < L)
    (ht : T ≤ t) (hT : 2 < T) (hk : 0 < k) (hν : 0 ≤ ν)
    (rate : 4*R*L+4*k ≤ ν*(T-2)*k)
    (many : t ≤ 2*R*r) (size : t ≤ 2*u)
    (color : ν*(u-1) ≤ a) (bases : r*(a-2) ≤ L*m) :
    t*t ≤ T*k*m := by
  have tp : 0 < t := by linarith
  have Tp : 0 < T := by linarith
  have rp : 0 < r := pos_of_mul_pos_right (by linarith : 0 < 2*R*r) (by linarith)
  have grow : ν*(T-2)*k*t ≤ ν*(t-2)*k*T := by
    nlinarith [mul_nonneg (mul_nonneg hν hk.le) (sub_nonneg.mpr ht)]
  have a1 : 2*R*L*t ≤ T*k*(a-2) := by
    nlinarith [mul_le_mul_of_nonneg_right rate tp.le,
      mul_le_mul_of_nonneg_right color (mul_pos Tp hk).le,
      mul_nonneg (mul_nonneg (mul_nonneg hν Tp.le) hk.le) (sub_nonneg.mpr size),
      mul_nonneg hk.le (sub_nonneg.mpr ht)]
  have a2 : 2*R*L*t*r ≤ T*k*(L*m) := by
    nlinarith [mul_le_mul_of_nonneg_right a1 rp.le,
      mul_le_mul_of_nonneg_left bases (mul_pos Tp hk).le]
  apply le_of_mul_le_mul_left _ hL
  nlinarith [mul_le_mul_of_nonneg_right many (mul_pos hL tp).le]

end ListCount
