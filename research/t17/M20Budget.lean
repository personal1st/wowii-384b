import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ConjectureLab.T17M20

open Finset

def above (s : Finset ℕ) (v : ℕ) := (s.filter (v < ·)).card
private def below (s : Finset ℕ) (v : ℕ) := (s.filter (· < v)).card

private theorem sum_mono (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ x ∈ s, f x ≤ g x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self _ _)) (ih (fun x hx => h x (mem_insert_of_mem hx)))

private theorem split_at (s : Finset ℕ) (v : ℕ) :
    above s v + below s v + (if v ∈ s then 1 else 0) = s.card := by
  unfold above below
  rw [card_filter, card_filter, ← sum_ite_eq' s v (fun _ => (1 : ℕ))]
  rw [← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _x ∈ s, (1 : ℕ) := by
      apply sum_congr rfl
      intro x _
      split_ifs <;> omega
    _ = s.card := by simp

private theorem swap (a b : Finset ℕ) :
    (∑ x ∈ a, above b x) = ∑ y ∈ b, below a y := by
  simp only [above, below, card_filter]
  rw [sum_comm]

private theorem rank_cap (top : ℕ) (a b : Finset ℕ) (hd : Disjoint a b)
    (bound : ∀ x ∈ a ∪ b, x ≤ top) (v : ℕ) (hv : v ≤ top) :
    v + above a v + above b v ≤ top := by
  have ds : Disjoint (a.filter (v < ·)) (b.filter (v < ·)) :=
    Finset.disjoint_left.mpr (fun _ hx hy =>
      Finset.disjoint_left.mp hd (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have sub : (a ∪ b).filter (v < ·) ⊆ range (top+1) \ range (v+1) := by
    intro x hx
    obtain ⟨hab, gt⟩ := mem_filter.mp hx
    have hi := bound x hab
    simp only [mem_sdiff, mem_range]
    omega
  have cnt := card_le_card sub
  rw [filter_union, card_union_of_disjoint ds,
      card_sdiff_of_subset (range_mono (by omega : v+1 ≤ top+1)), card_range, card_range] at cnt
  unfold above
  omega

/-- Each larger exterior label excludes values available to eight inner labels. -/
theorem joint_budget_for (top : ℕ) (ht : 8 ≤ top)
    (a b : Finset ℕ) (hc : a.card = 8) (hd : Disjoint a b)
    (bound : ∀ x ∈ a ∪ b, x ≤ top) :
    (∑ x ∈ a, x) + (∑ v ∈ b, (v + above b v - (top-8))) + 28 ≤ 8*top := by
  have hsum : (∑ x ∈ a, (above a x + below a x + 1)) = ∑ _x ∈ a, 8 := by
    apply sum_congr rfl
    intro x hx
    simpa [hx, hc] using split_at a x
  simp only [sum_add_distrib, sum_const, hc] at hsum
  change (∑ x ∈ a, above a x) + (∑ x ∈ a, below a x) + 8 = 64 at hsum
  have internal : (∑ x ∈ a, above a x) = 28 := by
    have := swap a a
    omega
  have total := sum_mono a (fun x => x + above a x + above b x) (fun _ => top)
    (fun x hx => rank_cap top a b hd bound x (bound x (mem_union_left b hx)))
  simp only [sum_add_distrib, sum_const, hc, internal] at total
  have nsmul : 8 • top = 8*top := by simp [nsmul_eq_mul]
  rw [nsmul] at total
  have loss := sum_mono b (fun v => v + above b v - (top-8)) (below a) (by
    intro v hv
    have hcap := rank_cap top a b hd bound v (bound v (mem_union_right a hv))
    have hnot : v ∉ a := fun ha => Finset.disjoint_left.mp hd ha hv
    have hsplit := split_at a v
    simp [hnot, hc] at hsplit
    omega)
  rw [← swap a b] at loss
  omega

theorem joint_budget (a b : Finset ℕ) (hc : a.card = 8) (hd : Disjoint a b)
    (bound : ∀ x ∈ a ∪ b, x ≤ 19) :
    (∑ x ∈ a, x) + (∑ v ∈ b, (v + above b v - 11)) ≤ 124 := by
  have h := joint_budget_for 19 (by decide) a b hc hd bound
  change (∑ x ∈ a, x) + (∑ v ∈ b, (v + above b v - 11)) + 28 ≤ 152 at h
  omega

theorem joint_budget_at_M19 (a b : Finset ℕ) (hc : a.card = 8) (hd : Disjoint a b)
    (bound : ∀ x ∈ a ∪ b, x ≤ 18) :
    (∑ x ∈ a, x) + (∑ v ∈ b, (v + above b v - 10)) ≤ 116 := by
  have h := joint_budget_for 18 (by decide) a b hc hd bound
  change (∑ x ∈ a, x) + (∑ v ∈ b, (v + above b v - 10)) + 28 ≤ 144 at h
  omega

end ConjectureLab.T17M20

#print axioms ConjectureLab.T17M20.joint_budget
#print axioms ConjectureLab.T17M20.joint_budget_at_M19
