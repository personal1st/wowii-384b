import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ConjectureLab.T17M22

open Finset

variable {V : Type*} [DecidableEq V]

/-- Count triangle incidences at the seven outside vertices by counting the
vertices of each triangle that lie outside the cone. -/
theorem sum_at_vertices (T : Finset (Finset V)) (W : Finset V) :
    (∑ w ∈ W, (T.filter (fun t => w ∈ t)).card) =
      ∑ t ∈ T, (t ∩ W).card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp [and_comm]

/-- Each triangle meeting both sides contributes to the cone's increment.
The search uses the resulting upper bound on the seven distinct exterior
counts, with a penalty of three for each triangle having one exterior point. -/
theorem mixed_triangle_budget (T : Finset (Finset V)) (W : Finset V) (B : ℕ)
    (triples : ∀ t ∈ T, t.card = 3)
    (budget : (∑ t ∈ T, if (t ∩ W).card = 0 then 0 else 3 - (t ∩ W).card) ≤ B) :
    (∑ w ∈ W, (T.filter (fun t => w ∈ t)).card) +
        3 * (T.filter (fun t => (t ∩ W).card = 1)).card ≤
      2 * B + 3 * (T.filter (fun t => (t ∩ W).card = 3)).card := by
  classical
  rw [sum_at_vertices]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ t ∈ T,
        (2 * (if (t ∩ W).card = 0 then 0 else 3 - (t ∩ W).card) +
          3 * (if (t ∩ W).card = 3 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have small : (t ∩ W).card ≤ 3 := by
        exact (Finset.card_le_card (show t ∩ W ⊆ t from Finset.inter_subset_left)).trans_eq (triples t ht)
      split_ifs <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 budget) _

end ConjectureLab.T17M22

#print axioms ConjectureLab.T17M22.mixed_triangle_budget
