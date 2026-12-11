import Mathlib.Data.Nat.Choose.Basic

namespace ConjectureLab.T41Sampling

/-- Mathlib proves that this descending-factorial formula equals Nat.choose. -/
private abbrev binom := Nat.fast_choose

/-- Number of samples with a specified vertex deleted in the first round,
when it has d neighbours in the pool. -/
private def firstGood (n m d : Nat) : Nat :=
  binom (n - 1) (n - m) -
    (binom (n - 1 - d) (n - m) + d * binom (n - 1 - d) (n - m - 1))

private def anchoredGood (n m d : Nat) : Nat :=
  binom (n - 1) (n - m) - binom (n - d) (n - m)

private def ranks (n : Nat) : List Nat :=
  List.range' 1 40 ++ List.replicate (n - 40) 1

private def lowerDegree (r : Nat) : Nat :=
  ((List.range' 2 9).find? (fun d => d * (d - 1) ≥ 2 * r)).getD 11

private def largeOK : Bool :=
  let n := 45
  let m := 28
  20 * binom n m < ((ranks n).map fun r => firstGood n m (lowerDegree r)).sum

/-- For any twenty gains and any level t, their sum is at least twenty
times t minus the sum of all shortfalls below t. Omit the retained anchor
from both the baseline and the shortfall sum. The degree-seven gain supplies t. -/
private def anchorOK (n m : Nat) : Bool :=
  let s := n - 1
  let base := firstGood s m
  let gain := fun d => anchoredGood s m d - base d
  let level := gain 7
  let degrees := (ranks n).map lowerDegree
  let shortfall := fun d => level - gain d
  let left := (degrees.map base).sum + 20 * level
  let right := 20 * binom s m + (degrees.map shortfall).sum
  degrees.all fun d => left + shortfall d > right + base d

private def endpoint (d : Nat) : Int :=
  ([200,200,200,200,200,162,46,-149,-116,-130,-162,-181,-192,-197,-199,-200,-201,-201]
    : List Int)[d-2]!

private def triangular (d : Nat) : Int :=
  if d == 7 then 6 else if d == 8 then 21 else if d == 9 then 43
  else if d == 10 then 21 else 0

private def scale (n : Nat) : Int := (n - 34 : Nat)

/-- The retained set has size k. Precompute the counts of samples with one
or two specified retained witnesses inside a union of h neighbourhood vertices. -/
private def terms (n k j : Nat) : Array Int :=
  ((List.range (n + 1)).map (fun h => (binom (n - h) (k - j) : Int))).toArray

private def edgeOK (n m : Nat) : Bool :=
  let z : Int := binom n m
  let p := terms n (n-m) 1
  let q := terms n (n-m) 2
  (List.range' 2 18).all fun d =>
    (List.range' d (20-d)).all fun e =>
      (List.range' 1 (d-1)).all fun c =>
        let h := d + e - c
        let t : Int := 2*(d-1)*(e-1)
        let s : Int := (d-1-c)*(e-1-c)*(d+e-2)
        let weight := endpoint d + endpoint e + (c : Int) * (triangular d + triangular e)
        scale n * weight * z * t ≤ 600000 * (t * p[h]! + s * q[h]!)

private def lowOK (n m : Nat) : Bool :=
  let z : Int := binom n m
  let values := ((List.range 20).map (firstGood n m)).toArray
  let bounds := (ranks n).map fun r =>
    let options := ((List.range' (lowerDegree r) (20 - lowerDegree r)).map fun (d : Nat) =>
      600000 * ((values[d]! : Nat) : Int) +
        scale n * z * ((d : Int) * endpoint d + 2 * (r : Int) * triangular d))
    options.foldl min (600000*z)
  20 * 600000 * z < bounds.sum

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem large_pool : largeOK = true := by decide +kernel
theorem anchored : ((List.range' 40 5).all fun n => anchorOK n (n-14)) = true := by
  decide +kernel

theorem edge_weights_40 : edgeOK 40 26 = true := by decide +kernel
theorem edge_weights_41 : edgeOK 41 27 = true := by decide +kernel
theorem edge_weights_42 : edgeOK 42 28 = true := by decide +kernel
theorem edge_weights_43 : edgeOK 43 29 = true := by decide +kernel
theorem edge_weights_44 : edgeOK 44 30 = true := by decide +kernel

theorem small_pools :
    (lowOK 40 26 && lowOK 41 27 && lowOK 42 28 && lowOK 43 29 && lowOK 44 30)
    = true := by decide +kernel

end ConjectureLab.T41Sampling

#print axioms ConjectureLab.T41Sampling.large_pool
#print axioms ConjectureLab.T41Sampling.anchored
#print axioms ConjectureLab.T41Sampling.edge_weights_40
#print axioms ConjectureLab.T41Sampling.edge_weights_41
#print axioms ConjectureLab.T41Sampling.edge_weights_42
#print axioms ConjectureLab.T41Sampling.edge_weights_43
#print axioms ConjectureLab.T41Sampling.edge_weights_44
#print axioms ConjectureLab.T41Sampling.small_pools
