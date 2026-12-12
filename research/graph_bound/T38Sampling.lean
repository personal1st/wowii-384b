import Mathlib.Data.Nat.Choose.Basic

namespace ConjectureLab.T38Sampling

private abbrev choose := Nat.fast_choose

-- Choose k retained positions, meeting a specified h-set exactly j times.
private def hits (n k h j : Nat) := choose h j * choose (n-h) (k-j)

private def ways (clique d : Nat) : Nat :=
  let s := 37-clique
  let k := min 2 clique
  let left := if clique = 5 then 12 else 14
  let drawn := choose clique k * choose (s-1) left
  let counts := (List.range (min clique d + 1)).map fun i =>
    let x := hits clique k i
    let y := hits (s-1) left (d-i)
    drawn - (x 0 * y 0 + x 0 * y 1 + x 1 * y 0)
  counts.foldl min drawn

private def good (clique : Nat) : Nat :=
  let ranks := (List.range' 1 37).filter fun r => clique == 0 || r != 6
  let degrees := (ranks.take (37-clique)).map fun r =>
    if r = 6 then 5 else ((List.range' 2 9).find? fun d => 2*r ≤ d*(d-1)).getD 11
  (degrees.map (ways clique)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem margins :
    good 5 * 98170800 = (15 * 98170800 + 20621023) * (choose 5 2 * choose 32 12) ∧
    good 0 * 81427824 = (18 * 81427824 + 3670981) * choose 37 14 ∧
    15 * (choose 5 2 * choose 32 12) < good 5 ∧
    18 * choose 37 14 < good 0 := by
  decide +kernel

end ConjectureLab.T38Sampling

#print axioms ConjectureLab.T38Sampling.margins
