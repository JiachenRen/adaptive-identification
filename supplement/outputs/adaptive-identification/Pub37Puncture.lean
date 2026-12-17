import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Finset.Card

/- Binary words are represented by their supports. On nested supports
   binary addition is set difference. -/
namespace Puncture
open Finset
variable {I : Type} [DecidableEq I]

def minimal (V : Finset (Finset I)) (x : Finset I) : Prop :=
  x ∈ V ∧ x.Nonempty ∧ ∀ y ∈ V, y ⊆ x → y.Nonempty → y = x

/-- Deleting the support of a minimal word kills precisely two words. -/
theorem kernel {V : Finset (Finset I)} {x : Finset I}
    (zero : ∅ ∈ V) (hx : minimal V x) :
    V.filter (fun y => y \ x = ∅) = {∅, x} := by
  ext y
  simp only [mem_filter, sdiff_eq_empty_iff_subset, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hy,h⟩
    exact or_iff_not_imp_left.mpr (fun ne => hx.2.2 _ hy h (nonempty_iff_ne_empty.mpr ne))
  · rintro (rfl | rfl)
    · exact ⟨zero,empty_subset _⟩
    · exact ⟨hx.1,Subset.rfl⟩

/-- Duplicates can merge. Every surviving hitting set still works before
    the deletion, and no prescribed support becomes empty. -/
theorem preserve {V S : Finset (Finset I)} {x : Finset I}
    (hx : minimal V x) (absent : x ∉ S) (sub : S ⊆ V) (hz : ∅ ∉ S) :
    let S' := S.image (fun y => y \ x)
    ∅ ∉ S' ∧ ∀ A : Finset I, (∀ y ∈ S', ∃ i ∈ y, i ∈ A) →
      ∀ y ∈ S, ∃ i ∈ y, i ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    have ne : y.Nonempty := nonempty_iff_ne_empty.mpr (by rintro rfl; exact hz hy)
    exact absent ((hx.2.2 y (sub hy) (sdiff_eq_empty_iff_subset.mp eq) ne) ▸ hy)
  · intro A h y hy
    obtain ⟨i,hi,ha⟩ := h _ (mem_image_of_mem _ hy)
    exact ⟨i,(mem_sdiff.mp hi).1,ha⟩

/-- The stopping condition implies that every light word is, over the
    integers, the sum of indicators of prescribed words. -/
theorem decompose (V S : Finset (Finset I)) (k : ℕ)
    (diff : ∀ a ∈ V, ∀ b ∈ V, b ⊆ a → a \ b ∈ V)
    (stop : ∀ z, minimal V z → z.card ≤ k → z ∈ S)
    (y : Finset I) (hy : y ∈ V) (small : y.card ≤ k) :
    ∃ A : Finset (Finset I), A ⊆ S ∧
      ∀ i : I, (A.filter fun z => i ∈ z).card = if i ∈ y then 1 else 0 := by
  induction y using Finset.strongInductionOn with
  | _ y ih =>
    rcases eq_empty_or_nonempty y with rfl | nonempty
    · exact ⟨∅,empty_subset _,by simp⟩
    let W := V.filter (fun z => z ⊆ y ∧ z.Nonempty)
    obtain ⟨x,hx,least⟩ := exists_min_image W card
      ⟨y,mem_filter.mpr ⟨hy,Subset.rfl,nonempty⟩⟩
    obtain ⟨hv,hxy,hn⟩ := mem_filter.mp hx
    have hm : minimal V x := by
      refine ⟨hv,hn,?_⟩
      intro z hz hzx hne
      exact eq_of_subset_of_card_le hzx (least z
        (mem_filter.mpr ⟨hz,hzx.trans hxy,hne⟩))
    have xs := stop x hm ((card_le_card hxy).trans small)
    obtain ⟨A,hs,ha⟩ := ih (y \ x) (sdiff_ssubset hxy hn)
      (diff y hy x hv hxy) ((card_le_card sdiff_subset).trans small)
    have fresh : x ∉ A := by
      intro h
      obtain ⟨i,hi⟩ := hn
      have hp := card_pos.mpr (show (A.filter fun z => i ∈ z).Nonempty from
        ⟨x,mem_filter.mpr ⟨h,hi⟩⟩)
      rw [ha] at hp
      simp [hi] at hp
    refine ⟨insert x A,insert_subset xs hs,?_⟩
    intro i
    by_cases h : i ∈ x
    · simp [filter_insert,h,fresh,ha,hxy h]
    · simp [filter_insert,h,ha]

end Puncture
