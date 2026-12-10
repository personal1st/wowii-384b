import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

namespace ConjectureLab.Q9M29Budget

open Finset

/-- Wedges beyond the minimum forced by nine positive degrees summing to 14. -/
def excess (degree : Fin 9 → ℕ) : ℕ :=
  ∑ i, (degree i - 1).choose 2

theorem wedge_count (degree : Fin 9 → ℕ) (positive : ∀ i, 0 < degree i)
    (total : ∑ i, degree i = 14) :
    ∑ i, (degree i).choose 2 = 5 + excess degree := by
  have steps (i : Fin 9) : (degree i).choose 2 =
      (degree i - 1) + (degree i - 1).choose 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive i))
    simp [hk, Nat.choose_succ_succ]
  have positiveSum : (∑ i, (degree i - 1 + 1)) = ∑ i, degree i := by
    apply sum_congr rfl
    intro i _
    have := positive i
    omega
  rw [sum_add_distrib] at positiveSum
  simp at positiveSum
  simp_rw [steps]
  rw [sum_add_distrib]
  unfold excess
  omega

/-- Classifying triples by the number of missing edges gives the inner
triangle count and an upper bound for the increase at the nine neighbours. -/
theorem inner_budget (n₀ n₁ n₂ n₃ L b : ℕ)
    (triples : n₀ + n₁ + n₂ + n₃ = 84)
    (edgeIncidences : n₁ + 2*n₂ + 3*n₃ = 49)
    (wedges : L = n₂ + 3*n₃)
    (labelBudget : 58 + 3*n₀ + b ≤ 216) :
    n₀ + n₃ = 35 + L ∧ b + 3*L ≤ 53 + 3*n₃ := by omega

private theorem degree_rigidity (degree : Fin 9 → ℕ) :
    (excess degree = 0 → ∀ i, degree i ≤ 2) ∧
    (excess degree ≤ 1 → (∀ i, degree i ≤ 3) ∧
        ∀ i j, 3 ≤ degree i → 3 ≤ degree j → i = j) := by
  let cost := fun i : Fin 9 => (degree i - 1).choose 2
  have bound (i : Fin 9) : cost i ≤ excess degree := by
    have h := sum_erase_add univ cost (mem_univ i)
    change cost i ≤ ∑ j, cost j
    omega
  have high (i : Fin 9) (hi : 3 ≤ degree i) : 0 < cost i :=
    Nat.choose_pos (by omega : 2 ≤ degree i - 1)
  refine ⟨?_, ?_⟩
  · intro zero i
    by_contra! hi
    have := high i hi
    have := bound i
    omega
  · intro small
    constructor
    · intro i
      by_contra! hi
      have three : 3 ≤ cost i :=
        Nat.choose_le_choose 2 (by omega : 3 ≤ degree i - 1)
      have := bound i
      omega
    · intro i j hi hj
      by_contra different
      have ei := sum_erase_add univ cost (mem_univ i)
      have ej := sum_erase_add (univ.erase i) cost
        (mem_erase.mpr ⟨Ne.symm different, mem_univ j⟩)
      have := high i hi
      have := high j hj
      change (∑ k, cost k) ≤ 1 at small
      omega

/-- For a matching exterior with total overlap d, zero overlap is impossible;
at d=1 the missing graph contains a triangle and has maximum degree two;
at d=2 its maximum degree is three with at most one degree-three vertex. -/
theorem overlap_cases (degree : Fin 9 → ℕ) (positive : ∀ i, 0 < degree i)
    (total : ∑ i, degree i = 14) (tri b d : ℕ) (unicyclic : tri ≤ 1)
    (inner : b + 3 * (∑ i, (degree i).choose 2) ≤ 53 + 3*tri)
    (outer : 42 ≤ b + 3*d) :
    0 < d ∧ (d = 1 → tri = 1 ∧ ∀ i, degree i ≤ 2) ∧
      (d = 2 → (∀ i, degree i ≤ 3) ∧ ∀ i j, 3 ≤ degree i → 3 ≤ degree j → i = j) := by
  rw [wedge_count degree positive total] at inner
  obtain ⟨low, unique⟩ := degree_rigidity degree
  exact ⟨by omega, fun hd => ⟨by omega, low (by omega)⟩, fun hd => unique (by omega)⟩

end ConjectureLab.Q9M29Budget

#print axioms ConjectureLab.Q9M29Budget.wedge_count
#print axioms ConjectureLab.Q9M29Budget.inner_budget
#print axioms ConjectureLab.Q9M29Budget.overlap_cases
