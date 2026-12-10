import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace ConjectureLab.T17M19Incidence

open Finset
variable {V : Type*} [DecidableEq V]

/-- Count a weight once at each endpoint of an exterior edge. -/
def load (edges : Finset (V × V)) (w : V × V → ℕ) (x : V) : ℕ :=
  ∑ e ∈ edges, ((if e.1 = x then w e else 0) + (if e.2 = x then w e else 0))

private theorem count_by_edges (edges : Finset (V × V)) (w : V × V → ℕ) (s : Finset V) :
    (∑ x ∈ s, load edges w x) =
      ∑ e ∈ edges, ((if e.1 ∈ s then w e else 0) + (if e.2 ∈ s then w e else 0)) := by
  unfold load
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib]
  simp

/-- For an independent set I take N to be its open neighbourhood. Every
incident edge has its other endpoint in N, with the same overlap weight. -/
theorem independent_load (edges : Finset (V × V)) (w : V × V → ℕ) (I N : Finset V)
    (cross : ∀ e ∈ edges, (e.1 ∈ I → e.2 ∈ N) ∧ (e.2 ∈ I → e.1 ∈ N)) :
    (∑ x ∈ I, load edges w x) ≤ ∑ y ∈ N, load edges w y := by
  rw [count_by_edges, count_by_edges]
  induction edges using Finset.induction_on with
  | empty => simp
  | @insert e es he ih =>
    obtain ⟨forward, backward⟩ := cross e (mem_insert_self _ _)
    rw [sum_insert he, sum_insert he]
    apply Nat.add_le_add _ (ih (fun p hp => cross p (mem_insert_of_mem hp)))
    split_ifs <;> grind

end ConjectureLab.T17M19Incidence

#print axioms ConjectureLab.T17M19Incidence.independent_load
