import Mathlib.Data.Rat.Lemmas

namespace ConjectureLab.T43Sampling

private def falling (n d : Nat) : Nat :=
  ((List.range d).map fun i => n - i).prod

/-- Probabilities of zero and one kept neighbour among d fixed positions,
when exactly k of n positions are kept. Used only with d ≤ n. -/
private def zeroOne (n k d : Nat) : ℚ × ℚ :=
  let den : ℚ := falling n d
  ((falling (n - k) d : ℚ) / den,
    ((d * k * falling (n - k) (d - 1) : Nat) : ℚ) / den)

private def contribution (clique kept pool marked degree : Nat) : ℚ :=
  let choices := (List.range (min clique degree + 1)).map fun inside =>
    let a := zeroOne clique kept inside
    let b := zeroOne (pool - 1) (pool - marked) (degree - inside)
    (marked : ℚ) / pool * (1 - a.1*b.1 - a.1*b.2 - a.2*b.1)
  choices.foldl min 1

private def rankDegree (rank : Nat) : Nat :=
  ((List.range 11).find? fun d => rank ≤ d * (d - 1) / 2).getD 11

private def lower (clique root marked : Nat) : ℚ :=
  let pool := 42 - clique
  let kept := min clique 2
  -- In the K6 and unstratified cases rank 6 has degree at least five.
  -- The unstratified case also has degree at least six at rank 10.
  let improved := fun i =>
    max (rankDegree i) (if i == 6 && clique != 5 then 5
                        else if i == 10 && clique == 0 then 6 else 0)
  let ranks := (((List.range' 1 42).filter fun i => i != root).map improved).take pool
  (clique - kept : Nat) +
    (ranks.map fun d => contribution clique kept pool marked d).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exact_margins :
    lower 5 6 24 - 21 = (21919557 : ℚ) / 197914850 ∧
    lower 6 10 24 - 21 = (23899 : ℚ) / 3851316 ∧
    lower 0 0 26 - 21 = (8630 : ℚ) / 752913 ∧
    21 < lower 5 6 24 ∧ 21 < lower 6 10 24 ∧ 21 < lower 0 0 26 := by
  decide +kernel

theorem above_twenty_one :
    21 < lower 5 6 24 ∧ 21 < lower 6 10 24 ∧ 21 < lower 0 0 26 :=
  exact_margins.2.2.2

end ConjectureLab.T43Sampling

#print axioms ConjectureLab.T43Sampling.above_twenty_one
