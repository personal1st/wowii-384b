module

public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

namespace ConjectureLab.TriangleBound

/-- Probability that a vertex is marked and has at least two unmarked neighbours.
Used only for positive degree; vertex marks are independent with probability 16/25. -/
public def success (d : Nat) : ℚ :=
  let p : ℚ := 16 / 25
  p * (1 - p ^ d - d * (1 - p) * p ^ (d - 1))

/-- Lower sum for 52 distinct triangle counts. The representative of count zero
contributes the trivial lower bound zero, then degree thresholds run from 2 to 11. -/
public def base52 : ℚ :=
  ((List.range 9).map (fun j => ((j + 1 : Nat) : ℚ) * success (j + 2))).sum + 6 * success 11

/-- Exact arithmetic needed in the averaging argument, including the odd-order threshold. -/
public theorem constants :
    25 < base52 ∧ 26 < base52 + success 11 ∧ 1 / 2 < success 11 := by
  unfold base52 success
  decide +kernel

/-- Given the expectation lower bound from the counting argument, integer rounding
gives enough removable vertices. Here the number of different counts is 52 + j. -/
public theorem round_lower_bound (j k : Nat)
    (h : base52 + (j : ℚ) * success 11 ≤ k) : 52 + j ≤ 2 * k := by
  obtain ⟨h52, h53, hs⟩ := constants
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    have h25 := lt_of_lt_of_le h52 h
    have : 25 < k := by exact_mod_cast h25
    omega
  | succ i =>
    have hi : (0 : ℚ) ≤ i := by exact_mod_cast Nat.zero_le i
    have slope := mul_le_mul_of_nonneg_left (le_of_lt hs) hi
    have hh : (52 : ℚ) + i < 2 * k := by
      push_cast at h
      grind
    have : 52 + i < 2 * k := by exact_mod_cast hh
    omega

end ConjectureLab.TriangleBound
