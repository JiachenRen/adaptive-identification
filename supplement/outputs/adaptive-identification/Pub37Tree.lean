import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/- Finite depth, with the two branches allowed to use different questions. -/
namespace ReadTree
open Finset
variable {X Y Q R : Type}

def side (e : Q → X → Bool) (T : Finset X) (g : Q) (b : Bool) :=
  T.filter fun x => e g x = b

inductive Can (e : Q → X → Bool) : Finset X → ℕ → Prop
  | leaf {T n} (h : T.card ≤ 1) : Can e T n
  | query {T n} (g : Q) (h : ∀ b, Can e (side e T g b) n) : Can e T (n+1)

theorem restrict {e : Q → X → Bool} {T S : Finset X} {n : ℕ}
    (h : Can e T n) (sub : S ⊆ T) : Can e S n := by
  induction h generalizing S with
  | leaf h => exact .leaf ((card_le_card sub).trans h)
  | query g _ ih =>
    apply Can.query g
    intro b
    exact ih b (fun x hx => mem_filter.mpr ⟨sub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)

theorem hard_child {e : Q → X → Bool} {T : Finset X} {n : ℕ}
    (h : ¬Can e T (n+1)) (g : Q) : ∃ b, ¬Can e (side e T g b) n := by
  by_contra! hall
  exact h (.query g hall)

/-- Learn the remaining coordinates after a projected answer is known. -/
theorem basis (e : Q → X → Bool) (T : Finset X) (qs : List Q)
    (sep : ∀ x ∈ T, ∀ y ∈ T, (∀ q ∈ qs, e q x = e q y) → x = y) :
    Can e T qs.length := by
  induction qs generalizing T with
  | nil => exact .leaf (card_le_one.mpr (fun x hx y hy => sep x hx y hy (by simp)))
  | cons g rest ih =>
    apply Can.query g
    intro b
    apply ih
    intro x hx y hy eq
    obtain ⟨xt,xg⟩ := mem_filter.mp hx
    obtain ⟨yt,yg⟩ := mem_filter.mp hy
    apply sep x xt y yt
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact xg.trans yg.symm
    · exact eq q hq

theorem pad {e : Q → X → Bool} {T : Finset X} {n : ℕ}
    (h : Can e T n) (k : ℕ) : Can e T (k+n) := by
  induction h with
  | leaf h => exact .leaf h
  | query g _ ih => exact .query g ih

/-- Simulate a projected tree, then complete by available questions.
A zero-length completion also covers the injective quotient. -/
theorem project (e : Q → X → Bool) (d : R → Y → Bool)
    (π : X → Y) (lift : R → Q) (rest : List Q) {U : Finset Y} {n : ℕ}
    (tree : Can d U n) (T : Finset X) (hits : ∀ x ∈ T, π x ∈ U)
    (answers : ∀ g x, e (lift g) x = d g (π x))
    (sep : ∀ x ∈ T, ∀ y ∈ T, π x = π y →
       (∀ q ∈ rest, e q x = e q y) → x = y) :
    Can e T (n+rest.length) := by
  induction tree generalizing T with
  | leaf small =>
    have h := basis e T rest (fun x hx y hy =>
       sep x hx y hy (card_le_one.mp small _ (hits x hx) _ (hits y hy)))
    exact (show Can e T _ from pad h _)
  | query g _ ih =>
    rw [Nat.succ_add]
    apply Can.query (lift g)
    intro b
    apply ih b
    · intro x hx
      obtain ⟨xt,xg⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hits x xt,(answers g x).symm.trans xg⟩
    · intro x hx y hy
      exact sep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1

theorem separates (e : Q → X → Bool) (T : Finset X) (n : ℕ)
    (count : T.card ≤ n+1)
    (sep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ g, e g x ≠ e g y) :
    Can e T n := by
  induction n generalizing T with
  | zero => exact .leaf count
  | succ n ih =>
    by_cases small : T.card ≤ 1
    · exact .leaf small
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨g,hg⟩ := sep x hx y hy ne
    apply Can.query g
    intro b
    have sub : side e T g b ⊆ T := filter_subset _ _
    have strict : side e T g b ⊂ T := by
      refine ⟨sub,fun rev => hg ?_⟩
      exact (mem_filter.mp (rev hx)).2.trans (mem_filter.mp (rev hy)).2.symm
    have lt := card_lt_card strict
    exact ih _ (by omega) (fun a ha c hc => sep a (sub ha) c (sub hc))

/-- If i probes have been used then i*t ≤ K. A split removing at least
t^2/K points preserves the invariant at the next step. -/
theorem reciprocal {i t s K : ℕ} (big : 0 < t) (budget : i*t ≤ K)
    (drop : t*t + K*s ≤ K*t) : (i+1)*s ≤ K := by
  have le : s ≤ t := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left K h.le]
  apply Nat.le_of_mul_le_mul_right _ big
  nlinarith [Nat.mul_le_mul_right s budget, Nat.mul_le_mul_left t le]

/-- Every sublist larger than T admits a split. At most k splits and
T-1 further pair separations suffice on every branch. -/
theorem greedy (e : Q → X → Bool) (S : Finset X) (T k : ℕ)
    (pos : 1 ≤ T) (kp : 0 < k)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ g, e g x ≠ e g y)
    (split : ∀ U ⊆ S, T < U.card → ∃ g, ∀ b,
       U.card*U.card + T*k*(side e U g b).card ≤ T*k*U.card) :
    Can e S (k+(T-1)) := by
  suffices claim : ∀ left i : ℕ, left+i=k → ∀ U ⊆ S, i*U.card ≤ T*k →
      Can e U (left+(T-1)) from claim k 0 (by omega) S (Subset.refl _) (by simp)
  intro left
  induction left with
  | zero =>
    intro i hi U sub budget
    have eq : i = k := by omega
    subst i
    have le : U.card ≤ T := Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using budget) kp
    exact separates e U _ (by omega) (fun x hx y hy => sep x (sub hx) y (sub hy))
  | succ left ih =>
    intro i hi U sub budget
    by_cases le : U.card ≤ T
    · exact separates e U _ (by omega) (fun x hx y hy => sep x (sub hx) y (sub hy))
    obtain ⟨g,hg⟩ := split U sub (by omega)
    rw [Nat.succ_add]
    apply Can.query g
    intro b
    exact ih (i+1) (by omega) _ (Subset.trans (filter_subset _ _) sub)
      (reciprocal (by omega) budget (hg b))


/-- The queries along one branch distinguish its endpoint from every
other candidate. Repeated queries can only decrease the set size. -/
theorem path {e : Q → X → Bool} {S : Finset X} {n : ℕ}
    (tree : Can e S n) (x : X) (hx : x ∈ S) :
    ∃ F : Finset Q, F.card ≤ n ∧
      ∀ y ∈ S, x ≠ y → ∃ q ∈ F, e q x ≠ e q y := by
  classical
  induction tree with
  | leaf small =>
    exact ⟨∅,by simp,fun y hy ne => (ne (card_le_one.mp small x hx y hy)).elim⟩
  | @query S n g _ ih =>
    obtain ⟨U,cap,ok⟩ := ih (e g x) (mem_filter.mpr ⟨hx,rfl⟩)
    refine ⟨insert g U,(card_insert_le ..).trans (by omega),?_⟩
    intro y hy ne
    by_cases hit : e g x = e g y
    · obtain ⟨q,hq,diff⟩ := ok y (mem_filter.mpr ⟨hy,hit.symm⟩) ne
      exact ⟨q,mem_insert_of_mem hq,diff⟩
    exact ⟨g,mem_insert_self ..,hit⟩

/-- A common query set must pay for all disjoint blocks. The relation W
specifies the pairs that it must separate. For a fixed list W includes
all distinct pairs. On one adaptive path W includes just center pairs. -/
theorem blocks {I : Type} [Fintype I] (addr : Q → I) (e : Q → X → Bool)
    (d : I → ℕ) (V : I → Finset X) (size : ∀ i, (V i).card = 2^(d i))
    (F : Finset Q) (W : X → X → Prop)
    (sep : ∀ x y, W x y → ∃ q ∈ F, e q x ≠ e q y)
    (realize : ∀ i, ∀ u ∈ V i, ∀ v ∈ V i, u ≠ v →
       ∃ x y, W x y ∧ ∀ q, e q x ≠ e q y → addr q = i ∧ e q u ≠ e q v) :
    ∑ i, d i ≤ F.card := by
  classical
  have each (i : I) : d i ≤ (F.filter (fun q => addr q = i)).card := by
    let U := F.filter fun q => addr q = i
    let code := fun (x : ↥(V i)) (j : ↥U) => e j.val x.val
    have inj : Function.Injective code := by
      intro u v same
      apply Subtype.ext
      by_contra ne
      obtain ⟨x,y,hw,answer⟩ := realize i u u.property v v.property ne
      obtain ⟨q,hq,diff⟩ := sep x y hw
      obtain ⟨hi,hne⟩ := answer q diff
      exact hne (congrFun same ⟨q,mem_filter.mpr ⟨hq,hi⟩⟩)
    have cap := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,size] at cap
    by_contra! lt
    exact (not_lt_of_ge cap) (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)
  have h : Set.MapsTo addr (↑F : Set Q) (↑(univ : Finset I) : Set I) :=
    fun _ _ => mem_univ _
  exact (sum_le_sum (fun i _ => each i)).trans (card_eq_sum_card_fiberwise h).symm.le

end ReadTree
