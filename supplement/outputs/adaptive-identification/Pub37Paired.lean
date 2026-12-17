import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A test g has answer e g x. The binary additions need only act as XOR
   under evaluation. In particular the lifts below range over the whole
   vector space, not just over the candidate list. -/
namespace Paired
open Finset
variable {G X P : Type}

def zeros (B : Finset G) (e : G → X → Bool) (v : X) : Finset G :=
  B.filter fun g => e g v = false

def agrees (B : Finset G) (e : G → X → Bool) (twin : G → G) (x y : X) :=
  ∀ g ∈ B, twin g ∈ B → e g x = e g y

theorem choose_lift [Fintype X] (B : Finset G) (e : G → X → Bool)
    (twin : G → G) (a : X) :
    ∃ v, agrees B e twin v a ∧
      ∀ w, agrees B e twin w a → (zeros B e w).card ≤ (zeros B e v).card := by
  classical
  let U := univ.filter fun x => agrees B e twin x a
  have ha : a ∈ U := mem_filter.mpr ⟨mem_univ _, fun _ _ _ => rfl⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image U (fun x => (zeros B e x).card) ⟨a,ha⟩
  exact ⟨v,(mem_filter.mp hv).2,fun w hw => hm w (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩

/-- The intersection of kernels of the zero forms and f contains only 0.
This is the dual spanning criterion, with no assumed minimal codeword. -/
theorem annihilator [Add X] [Zero X] (B : Finset G) (e : G → X → Bool) (f : G) (twin : G → G)
    (add : ∀ g x y, e g (x+y) = xor (e g x) (e g y))
    (pair : ∀ g x, e (twin g) x = xor (e g x) (e f x))
    (sep : ∀ x, (∀ g ∈ B, e g x = false) → x = 0)
    (v : X) (one : e f v = true)
    (best : ∀ w, agrees B e twin w v → (zeros B e w).card ≤ (zeros B e v).card)
    (u : X) (fu : e f u = false) (kill : ∀ g ∈ zeros B e v, e g u = false) :
    u = 0 := by
  have fix : agrees B e twin (v+u) v := by
    intro g bg bt
    have gu : e g u = false := by
      cases h : e g v with
      | false => exact kill g (mem_filter.mpr ⟨bg,h⟩)
      | true =>
        have t := kill (twin g) (mem_filter.mpr ⟨bt,by rw [pair,h,one]; rfl⟩)
        simpa [pair,fu] using t
    simp [add,gu]
  have inc : zeros B e v ⊆ zeros B e (v+u) := by
    intro g hg
    obtain ⟨bg,hv⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨bg,by rw [add,hv,kill g hg]; rfl⟩
  have same := eq_of_subset_of_card_le inc (best _ fix)
  apply sep
  intro g bg
  cases h : e g v with
  | false => exact kill g (mem_filter.mpr ⟨bg,h⟩)
  | true =>
    cases hu : e g u with
    | false => rfl
    | true =>
      have mem : g ∈ zeros B e (v+u) := mem_filter.mpr ⟨bg,by rw [add,h,hu]; rfl⟩
      rw [← same] at mem
      exact Bool.noConfusion (h.symm.trans (mem_filter.mp mem).2)

/-- No projection along v identifies two points unless v is a difference. -/
theorem injects {Y : Type} [AddCommGroup Y] (B : Finset G) (e : G → Y → Bool) (f : G)
    (add : ∀ g x y, e g (x+y) = xor (e g x) (e g y))
    (v : Y) (one : e f v = true) (two : ∀ x : Y, x+x=0)
    (ann : ∀ u, e f u = false → (∀ g ∈ zeros B e v, e g u = false) → u=0)
    (x y : Y) (miss : x+y ≠ v) (h : ∀ g ∈ zeros B e v, e g x = e g y) :
    x=y := by
  have kill : ∀ g ∈ zeros B e v, e g (x+y) = false := by
    intro g hg
    rw [add,h g hg]
    cases e g y <;> rfl
  have cancel : ∀ a b : Y, a+b=0 → a=b := fun a b hab =>
    add_right_cancel (hab.trans (two b).symm)
  cases hxy : e f (x+y) with
  | false => exact cancel _ _ (ann _ hxy kill)
  | true =>
    apply False.elim
    apply miss
    apply cancel
    apply ann
    · rw [add,hxy,one]; rfl
    · intro g hg
      rw [add,kill g hg,(mem_filter.mp hg).2]; rfl


/-- Cross-multiplied w(k-1)/w(k), written with k = j+1. -/
theorem lift_ratio (j z M : ℕ)
    (h : 2*z*((2*j+3)*(j+1)) ≤ M*((2*j+1)*(j+2))) :
    2*((j+1)*(2*(j+1)+1))*z + M ≤ ((j+1)*(2*(j+1)+1))*M := by
  nlinarith

/-- The large lifts need distinct crossing differences. A and C are the
    projected points on the two f-sides. e is k(2k+1). -/
theorem crossing [DecidableEq P] (U A C : Finset P) (diff : P → P → P)
    (M e : ℕ) (he : 1 ≤ e) (pos : 0 < M) (z : P → ℕ)
    (cap : ∀ p ∈ U, z p ≤ M)
    (mean : M*U.card ≤ 2*∑ p ∈ U, z p)
    (small : ∀ p ∈ U, p ∉ (A ×ˢ C).image (fun x => diff x.1 x.2) →
      2*e*z p + M ≤ e*M) :
    2*U.card ≤ e*(A.card+C.card)^2 := by
  classical
  let D := (A ×ˢ C).image (fun x => diff x.1 x.2)
  have line (p) (hp : p ∈ U) :
      2*e*z p + M ≤ e*M + (if p ∈ D then 2*e*M else 0) := by
    split
    · have H := Nat.mul_le_mul_left (2*e) (cap p hp)
      have hh := Nat.mul_le_mul_right M he
      nlinarith
    · rename_i hn
      simpa using small p hp hn
  have hs := sum_le_sum line
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← sum_filter] at hs
  have hc : (U.filter (fun p => p ∈ D)).card ≤ A.card*C.card := by
    calc
      _ ≤ D.card := card_le_card (fun _ h => (mem_filter.mp h).2)
      _ ≤ (A ×ˢ C).card := card_image_le
      _ = _ := card_product _ _
  have avg := Nat.mul_le_mul_left e mean
  have base : U.card*M ≤ (U.filter (fun p => p ∈ D)).card*(2*e*M) := by
    nlinarith
  have bound := base.trans (Nat.mul_le_mul_right (2*e*M) hc)
  have sq : 4*A.card*C.card ≤ (A.card+C.card)^2 := by
    rcases le_total A.card C.card with le|le
    · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le; rw [ht]; nlinarith
    · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le; rw [ht]; nlinarith
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith [Nat.mul_le_mul_right (e*M) sq]


/-- The maximum on each equal-sized fiber does at least as well as a
uniform lift. The input total is the character average on f = 1. -/
theorem best_mean (U : Finset P) (L : P → Finset X) (B : Finset G)
    (a : G → X → Bool) (v : P → X) (s : ℕ) (pos : 0 < s)
    (size : ∀ p ∈ U, (L p).card = s)
    (best : ∀ p ∈ U, ∀ w ∈ L p, (zeros B a w).card ≤ (zeros B a (v p)).card)
    (avg : B.card*U.card*s = 2 * ∑ p ∈ U, ∑ w ∈ L p, (zeros B a w).card) :
    B.card*U.card ≤ 2 * ∑ p ∈ U, (zeros B a (v p)).card := by
  have line (p) (hp : p ∈ U) :
      (∑ w ∈ L p, (zeros B a w).card) ≤ (zeros B a (v p)).card * s := by
    apply (sum_le_sum (best p hp)).trans
    simp [size p hp,mul_comm]
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [avg,mul_assoc,sum_mul]
  exact Nat.mul_le_mul_left 2 (sum_le_sum line)

/-- Pairing over an answer hyperplane. The image counts restrictions
as linear parts. The two possible sizes of each fiber give the loss. -/
theorem pair_count [DecidableEq G] [DecidableEq P] (B : Finset G) (π : G → P)
    (twin : G → G) (ne : ∀ g, g ≠ twin g)
    (fiber : ∀ g h, π h = π g ↔ h=g ∨ h=twin g) :
    2*(B.image π).card + (B.filter fun g => twin g ∈ B).card = 2*B.card := by
  classical
  let Q := B.filter fun g => twin g ∈ B
  have localCount (p) (hp : p ∈ B.image π) :
      2 + (Q.filter fun h => π h = p).card = 2*(B.filter fun h => π h = p).card := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    have again : twin (twin g) = g := by
      have q := (fiber (twin g) g).mp ((fiber g (twin g)).mpr (Or.inr rfl)).symm
      exact (q.resolve_left (ne g)).symm
    by_cases h : twin g ∈ B
    · have e : B.filter (fun a => π a = π g) = {g, twin g} := by
        ext a
        simp only [mem_filter,fiber,mem_insert,mem_singleton]
        exact ⟨And.right,fun ha => ⟨by rcases ha with rfl|rfl <;> assumption,ha⟩⟩
      have d : Q.filter (fun a => π a = π g) = {g, twin g} := by
        ext a
        simp only [Q,mem_filter,fiber,mem_insert,mem_singleton]
        refine ⟨And.right,fun ha => ⟨?_,ha⟩⟩
        rcases ha with rfl|rfl
        · exact ⟨hg,h⟩
        · exact ⟨h,by rwa [again]⟩
      rw [e,d]; simp [ne g]
    · have e : B.filter (fun a => π a = π g) = {g} := by
        ext a
        simp only [mem_filter,fiber,mem_singleton]
        exact ⟨fun q => q.2.resolve_right (by rintro rfl; exact h q.1),
          by rintro rfl; exact ⟨hg,Or.inl rfl⟩⟩
      have d : Q.filter (fun a => π a = π g) = ∅ := by
        ext a
        simp [Q,fiber]
        intro ha ht
        constructor <;> rintro rfl <;> contradiction
      rw [e,d]; simp
  have ex := sum_congr (s₁ := B.image π) rfl localCount
  have counted (S : Finset G) (sub : S ⊆ B) :
      (∑ p ∈ B.image π, (S.filter fun a => π a = p).card) = S.card := by
    exact (card_eq_sum_card_fiberwise (show Set.MapsTo π ↑S ↑(B.image π) from
      fun _ h => mem_image_of_mem _ (sub h))).symm
  rw [sum_add_distrib, ← mul_sum, counted Q (filter_subset _ _),
      counted B (Subset.refl _), sum_const, smul_eq_mul] at ex
  dsimp only [Q] at ex
  rwa [mul_comm _ 2] at ex

end Paired
