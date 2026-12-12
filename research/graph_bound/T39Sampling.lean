import Mathlib.Data.Nat.Choose.Basic

namespace ConjectureLab.T39Sampling

private abbrev choose := Nat.fast_choose

-- Sample m of n vertices. Count samples where a given vertex is among
-- the m and has at least two neighbours among the n-m retained vertices.
private def first (n m d : Nat) : Nat :=
  choose (n-1) (n-m) -
    (choose (n-1-d) (n-m) + d * choose (n-1-d) (n-m-1))

-- Count the improvement when one of these d neighbours is permanently
-- retained outside the pool. The other d-1 neighbours are still in the pool.
private def gain (n m d : Nat) : Nat :=
  choose (n-1) (n-m) - choose (n-d) (n-m) - first n m d

private def degree (rank : Nat) : Nat :=
  ((List.range' 2 9).find? fun d => d * (d-1) ≥ 2 * rank).getD 11

private def ranks (n : Nat) := List.range' 1 38 ++ List.replicate (n-38) 1

private def many : Bool :=
  19 * choose 45 27 < ((ranks 45).map fun r => first 45 27 (degree r)).sum

-- Bound any 21 neighbour increments from below at the level of the gain
-- for degree seven, removing both the anchor's baseline and its shortfall.
private def high (n : Nat) : Bool :=
  let s := n-1
  let m := n-14
  let level := gain s m 7
  let shortfall := fun d => level - gain s m d
  let degrees := (ranks n).map degree
  let lhs := (degrees.map (first s m)).sum + 21 * level
  let rhs := 19 * choose s m + (degrees.map shortfall).sum
  degrees.all fun d => lhs + shortfall d > rhs + first s m d

private def sample (n : Nat) := n - 13 - (n - 37) / 3
private def anchored (n : Nat) := n - 14 - (n - 38) / 3

private def a (d : Nat) : Int :=
  (#[712,905,852,734,408,151,-182,-598,-914,33,-5,-51,-74,-81,-65,-80,-77,-73,-70]
    : Array Int)[d-2]!

private def b (d : Nat) : Nat :=
  (#[0,0,0,0,34,47,71,87,117,7,0,0,0,0,0,0,0,0,0] : Array Nat)[d-2]!

private def terms (n k : Nat) : Array Int :=
  ((List.range (n+1)).map fun h => (choose (n-h) k : Int)).toArray

-- Multiply by 100000 * Z * W * 2(d-1)(e-1). Each of the two samples
-- has its own denominator Z or W. Require feasible neighbourhood unions.
private def edges (n : Nat) : Bool :=
  let m := sample n
  let f := anchored n
  let z : Int := choose n m
  let w : Int := choose (n-1) f
  let p := terms n (n-m-1)
  let q := terms n (n-m-2)
  let g := ((List.range 21).map fun d => (gain (n-1) f d : Int)).toArray
  (List.range' 2 19).all fun d =>
    (List.range' d (21-d)).all fun e =>
      (List.range' 1 (d-1)).all fun c =>
        let h := d+e-c
        if h > n then true else
        let t : Int := 2*(d-1)*(e-1)
        let u : Int := (d-1-c)*(e-1-c)*(d+e-2)
        let wt := a d + a e + (c : Int) * ((b d : Int) + b e)
        let extra := (if d ≥ 11 then g[e]! else 0) + (if e ≥ 11 then g[d]! else 0)
        wt * z * w * t ≤ 100000 * w * (t * p[h]! + u * q[h]!) + 4200 * z * t * extra

private def total (n : Nat) : Bool :=
  let m := sample n
  let f := anchored n
  let z : Int := choose n m
  let w : Int := choose (n-1) f
  let base : Int := ((ranks n).map fun r => first (n-1) f (degree r)).sum
  let offsets := ((List.range 21).map fun d =>
    let penalty := if d ≥ 11 then base - 19*w - (first (n-1) f d : Int) else 0
    100000*w*(first n m d : Int) + 4200*z*penalty).toArray
  let values := (ranks n).map fun r =>
    let choices := (List.range' (degree r) (21-degree r)).map fun (d : Nat) =>
      offsets[d]! + z*w*((d : Int)*a d + 2*(r : Int)*b d)
    choices.foldl min (100000*z*w)
  19 * 100000 * z * w < values.sum

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem many_vertices : many = true := by decide +kernel
theorem high_degrees : (List.range' 38 7).all high = true := by decide +kernel
theorem weights38 : edges 38 = true := by decide +kernel
theorem weights39 : edges 39 = true := by decide +kernel
theorem weights40 : edges 40 = true := by decide +kernel
theorem weights41 : edges 41 = true := by decide +kernel
theorem weights42 : edges 42 = true := by decide +kernel
theorem weights43 : edges 43 = true := by decide +kernel
theorem weights44 : edges 44 = true := by decide +kernel
theorem low_degrees : (List.range' 38 7).all total = true := by decide +kernel

end ConjectureLab.T39Sampling

#print axioms ConjectureLab.T39Sampling.many_vertices
#print axioms ConjectureLab.T39Sampling.high_degrees
#print axioms ConjectureLab.T39Sampling.weights38
#print axioms ConjectureLab.T39Sampling.weights39
#print axioms ConjectureLab.T39Sampling.weights40
#print axioms ConjectureLab.T39Sampling.weights41
#print axioms ConjectureLab.T39Sampling.weights42
#print axioms ConjectureLab.T39Sampling.weights43
#print axioms ConjectureLab.T39Sampling.weights44
#print axioms ConjectureLab.T39Sampling.low_degrees
