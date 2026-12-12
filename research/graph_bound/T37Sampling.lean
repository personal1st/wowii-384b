import Mathlib.Data.Nat.Choose.Basic

namespace ConjectureLab.T37Sampling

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


-- t=36 uses 35 different positive counts, t=37 uses 36.
private def ranks (t n : Nat) := List.range' 1 (t-1) ++ List.replicate (n-(t-1)) 1

private def many (t n m : Nat) : Bool :=
  (t-1)/2 * choose n m < ((ranks t n).map fun r => first n m (degree r)).sum

private def high (t n : Nat) : Bool :=
  let s := n-1
  let m := n-13
  let threshold := if t = 36 then 17 else 21
  let level := gain s m (if t = 37 ∧ n = 36 then 6 else 7)
  let shortfall := fun d => level - gain s m d
  let degrees := (ranks t n).map degree
  let lhs := (degrees.map (first s m)).sum + threshold * level
  let rhs := (t-1)/2 * choose s m + (degrees.map shortfall).sum
  degrees.all fun d => lhs + shortfall d > rhs + first s m d

-- The interval endpoints are in hundredths. hi=0 denotes infinity, with
-- multiplier zero. All weights, including beta, are in millionths.
private structure Cert where
  lo : Nat
  hi : Nat
  beta : Nat
  a : Array Int
  b : Array Nat
  anchor : Array Nat

private def simple : Cert :=
  ⟨0, 0, 0,
   #[2500, 2500, 2500, 2500, 2500, 940, -1420, -1550, -2000, -2250, -2400, -2500, -2800, -2700, -2550],
   #[0, 0, 0, 0, 0, 260, 560, 310, 110, 0, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def cert0 : Cert :=
  ⟨0, 25, 1247508,
   #[11999, 14562, 13693, 11571, 5086, -1718, -9647, -13891, -11974, -17146, -5281, -4069, -2990, -1551, -168, -691, -534, -253, -259],
   #[0, 0, 0, 0, 870, 1497, 2121, 2121, 1571, 1814, 567, 384, 240, 121, 0, 36, 20, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 0, 14659, 0, 46031, 52743, 58030, 67523, 76946, 73232, 74249, 76628, 76385]⟩

private def cert1 : Cert :=
  ⟨25, 35, 639088,
   #[11689, 14718, 13817, 11642, 5090, -1378, -10066, -9459, -9018, -4855, -3635, -116, -1948, -1629, -413, -901, -626, -631, -534],
   #[0, 0, 0, 27, 866, 1426, 2181, 1634, 1276, 655, 424, 13, 158, 108, 0, 36, 0, 9, 0],
   #[0, 0, 0, 0, 0, 0, 0, 16045, 25833, 45516, 53499, 71322, 63124, 64931, 74405, 70069, 71522, 71588, 72170]⟩

private def cert2 : Cert :=
  ⟨35, 43, 457331,
   #[11439, 14749, 13747, 11653, 5093, -1382, -9953, -13808, -4176, -5533, 414, 273, -125, -349, -1169, -624, -596, -632, -665],
   #[0, 0, 0, 16, 863, 1429, 2161, 2118, 746, 721, 0, 0, 0, 0, 54, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 1300, 42022, 42725, 69704, 75759, 75283, 74546, 67180, 69958, 71826, 70804, 69704]⟩

private def cert3 : Cert :=
  ⟨43, 0, 0,
   #[9355, 11045, 10499, 9175, 4835, 1665, -3190, -5549, -530, -388, 454, 298, -43, -119, -145, -146, -96, -125, -113],
   #[0, 0, 0, 0, 543, 690, 1034, 1032, 252, 148, 20, 0, 0, 0, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 9564, 36782, 46083, 56613, 59172, 58547, 59306, 59822, 60182, 61141, 60639, 60790]⟩

private def cert4 : Cert :=
  ⟨0, 35, 797616,
   #[9586, 11842, 11260, 9733, 4051, -1563, -8487, -12147, -10271, -11538, -4277, -1389, -1840, -338, -30, -93, -173, -136, -143],
   #[0, 0, 0, 0, 771, 1266, 1822, 1822, 1334, 1246, 460, 155, 153, 28, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 0, 11992, 9886, 37506, 51597, 49949, 59542, 62045, 61752, 61220, 61657, 61519]⟩

private def cert5 : Cert :=
  ⟨35, 0, 0,
   #[7305, 9045, 8577, 7498, 3709, 1270, -2514, -4655, -2104, -381, -489, -480, 45, -94, -105, 16, 5, 0, -1],
   #[0, 0, 0, 0, 500, 563, 823, 854, 389, 124, 91, 64, 0, 0, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 7934, 24318, 36178, 39791, 42132, 46393, 46133, 46621, 48457, 48440, 48488, 48508]⟩


private def terms (n k : Nat) : Array Int :=
  ((List.range (n+1)).map fun h => (choose (n-h) k : Int)).toArray

private def sample (t n : Nat) := if t = 36 then n-13 else n-12-(n-34)/3
private def anchored (t n : Nat) := if t = 36 then n-13 else n-13-(n-36)/3
private def cap (t : Nat) := if t = 36 then 16 else 20

private def edges (t n : Nat) (cert : Cert) : Bool :=
  let m := sample t n
  let f := anchored t n
  let z : Int := choose n m
  let w : Int := choose (n-1) f
  let p := terms n (n-m-1)
  let q := terms n (n-m-2)
  let g := ((List.range (cap t + 1)).map fun d => (gain (n-1) f d : Int)).toArray
  (List.range' 2 (cap t - 1)).all fun d =>
    (List.range' d (cap t + 1 - d)).all fun e =>
      (List.range' 1 (d-1)).all fun c =>
        let h := d+e-c
        if h > n then true else
        let r : Int := 2*(d-1)*(e-1)
        let u : Int := (d-1-c)*(e-1-c)*(d+e-2)
        let wt := cert.a[d-2]! + cert.a[e-2]! + (c : Int) * (cert.b[d-2]! + cert.b[e-2]! : Nat)
        let extra := (cert.anchor[d-2]! : Int)*g[e]! + (cert.anchor[e-2]! : Int)*g[d]!
        wt*z*w*r ≤ 1000000*w*(r*p[h]! + u*q[h]!) + z*r*extra

-- Scale each vertex contribution by 100 * 10^6 * Z * W. The loss beta*H
-- goes on the right once, after taking the minimum at each rank.
private def total (t n : Nat) (cert : Cert) : Bool :=
  let m := sample t n
  let f := anchored t n
  let threshold : Int := (t-1)/2
  let z : Int := choose n m
  let w : Int := choose (n-1) f
  let a := ((List.range (cap t + 1)).map fun d => (first (n-1) f d : Int)).toArray
  let base := ((ranks t n).map fun r => a[degree r]!).sum
  let beta : Int := cert.beta
  let values := (ranks t n).map fun r =>
    let options := (List.range' (degree r) (cap t + 1 - degree r)).map fun (d : Nat) =>
      let endpoint := (d : Int)*cert.a[d-2]! + 2*(r : Int)*cert.b[d-2]!
      let penalty := (cert.anchor[d-2]! : Int)*(100*(base - threshold*w - a[d]!) + cert.lo*w)
      let increase := 100*beta*(a[d]! - a[degree r]!)
      100000000*w*(first n m d : Int) + z*(100*w*endpoint + penalty + increase)
    options.foldl min (100000000*z*w)
  z*w*(threshold*100000000 + beta*cert.hi) < values.sum

private def check (t n : Nat) (c : Cert) : Bool :=
  c.a.size == cap t - 1 && c.b.size == c.a.size && c.anchor.size == c.a.size &&
    (c.hi != 0 || c.beta == 0) && edges t n c && total t n c

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem direct :
    many 36 38 23 = true ∧ many 37 45 27 = true ∧
    (List.range' 35 3).all (high 36) = true ∧
    (List.range' 36 9).all (high 37) = true := by decide +kernel

theorem intervals :
    (simple.lo, simple.hi) = (0, 0) ∧
    [cert0,cert1,cert2,cert3].map (fun c => (c.lo, c.hi)) = [(0,25),(25,35),(35,43),(43,0)] ∧
    [cert4,cert5].map (fun c => (c.lo, c.hi)) = [(0,35),(35,0)] := by decide +kernel

theorem t36 : (List.range' 35 3).all (fun n => check 36 n simple) = true := by decide +kernel

theorem t37_n36 : [cert0,cert1,cert2,cert3].all (check 37 36) = true := by decide +kernel
theorem t37_n37 : [cert4,cert5].all (check 37 37) = true := by decide +kernel
theorem t37_n38 : [cert4,cert5].all (check 37 38) = true := by decide +kernel
theorem t37_n39 : [cert4,cert5].all (check 37 39) = true := by decide +kernel
theorem t37_n40 : [cert4,cert5].all (check 37 40) = true := by decide +kernel
theorem t37_n41 : [cert4,cert5].all (check 37 41) = true := by decide +kernel
theorem t37_n42 : [cert4,cert5].all (check 37 42) = true := by decide +kernel
theorem t37_n43 : [cert4,cert5].all (check 37 43) = true := by decide +kernel
theorem t37_n44 : [cert4,cert5].all (check 37 44) = true := by decide +kernel

end ConjectureLab.T37Sampling

#print axioms ConjectureLab.T37Sampling.direct
#print axioms ConjectureLab.T37Sampling.intervals
#print axioms ConjectureLab.T37Sampling.t36
#print axioms ConjectureLab.T37Sampling.t37_n36
#print axioms ConjectureLab.T37Sampling.t37_n37
#print axioms ConjectureLab.T37Sampling.t37_n38
#print axioms ConjectureLab.T37Sampling.t37_n39
#print axioms ConjectureLab.T37Sampling.t37_n40
#print axioms ConjectureLab.T37Sampling.t37_n41
#print axioms ConjectureLab.T37Sampling.t37_n42
#print axioms ConjectureLab.T37Sampling.t37_n43
#print axioms ConjectureLab.T37Sampling.t37_n44
