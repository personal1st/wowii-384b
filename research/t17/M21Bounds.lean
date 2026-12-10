import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ConjectureLab.T17M21

open Finset

private theorem sum_mono (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ s, f x ≤ g x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self _ _)) (ih (fun x hx => h x (mem_insert_of_mem hx)))

/-- Compare two equally large sets of counts across a threshold. -/
private theorem sum_compare (a b : Finset ℕ) (p : ℕ) (hc : a.card = b.card)
    (ha : ∀ x ∈ a \ b, x ≤ p) (hb : ∀ x ∈ b \ a, p ≤ x) :
    (∑ x ∈ a, x) ≤ ∑ x ∈ b, x := by
  have hc' : (a \ b).card = (b \ a).card := by rw [card_sdiff, card_sdiff, hc, inter_comm]
  have l := sum_mono (a \ b) id (fun _ => p) ha
  have r := sum_mono (b \ a) (fun _ => p) id hb
  simp only [sum_const, hc'] at l r
  have sa := Finset.sum_union (f := id) (disjoint_sdiff_inter a b)
  have sb := Finset.sum_union (f := id) (disjoint_sdiff_inter b a)
  rw [sdiff_union_inter] at sa sb
  rw [inter_comm b a] at sb
  exact sa.trans_le ((Nat.add_le_add_right (l.trans r) _).trans_eq sb.symm)

/-- Eight distinct neighbour counts below the central value 21 sum to at most 132. -/
theorem neighbour_sum (s : Finset ℕ) (hc : s.card = 8) (h : ∀ x ∈ s, x < 21) :
    (∑ x ∈ s, x) ≤ 132 := by
  let top : Finset ℕ := {13, 14, 15, 16, 17, 18, 19, 20}
  have eq : s.card = top.card := hc.trans (by decide)
  apply (sum_compare s top 13 eq ?_ ?_).trans_eq (by decide)
  · intro x hx
    obtain ⟨hs, ht⟩ := mem_sdiff.mp hx
    have small := h x hs
    simp [top] at ht
    omega
  · intro x hx
    have ht := (mem_sdiff.mp hx).1
    simp [top] at ht
    omega

/-- Seven distinct positive exterior counts sum to at least 28. -/
theorem exterior_sum (s : Finset ℕ) (hc : s.card = 7) (h : ∀ x ∈ s, 0 < x) :
    28 ≤ ∑ x ∈ s, x := by
  let low : Finset ℕ := {1, 2, 3, 4, 5, 6, 7}
  have eq : low.card = s.card := (by decide : low.card = 7).trans hc.symm
  apply (show 28 = ∑ x ∈ low, x by decide).trans_le (sum_compare low s 7 eq ?_ ?_)
  · intro x hx
    have hl := (mem_sdiff.mp hx).1
    simp [low] at hl
    omega
  · intro x hx
    obtain ⟨hs, hl⟩ := mem_sdiff.mp hx
    have pos := h x hs
    simp [low] at hl
    omega

end ConjectureLab.T17M21

#print axioms ConjectureLab.T17M21.neighbour_sum
#print axioms ConjectureLab.T17M21.exterior_sum
