import Mathlib.Data.Nat.Choose.Basic

namespace ConjectureLab.T35Sampling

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



private def ranks (t n : Nat) := List.range' 1 (t-1) ++ List.replicate (n-(t-1)) 1

-- First exclude dense centres of degree 4, then of degrees 5 to 8.
-- Scale all probabilities by 1000 * binom(30,20).
private def liftDegree (cutoff r : Nat) : Nat :=
  let d := degree r
  if d ≥ cutoff ∧ 2*r + 2*d ≥ d*(d-1)+8 then d+1 else d

private def dense (d : Nat) : Bool :=
  let rs := List.range' 1 30
  let z := choose 30 20
  let q := fun i => 1000 * first 30 20 i
  let g := 85 * z
  let deg := liftDegree (if d = 4 then 5 else 4)
  let val := fun r => min (q (deg r) + g) (q (max (deg r) (1 + (2*r+2)/3)))
  let centres := List.range' 1 (choose d 2)
  let loss := (centres.map fun r => val r - q d).foldl max 0
  let exc := if d = 4 then (rs.map fun r => q (deg r) - q (degree r)).foldl max 0 else 0
  15000*z + (d+6)*g + loss + exc < (rs.map val).sum

-- For 33 and 35 allow one exception. For 31 the improved degree
-- condition holds at every rank after the dense-centre exclusion.
private def raised (t : Nat) := liftDegree (if t = 31 then 4 else 5)

private def worst (t : Nat) (rs : List Nat) (f : Nat → Nat → Int) : Int :=
  let vals := rs.map fun r => (f r (raised t r), f r (degree r))
  let loss := (vals.map fun x => x.1 - x.2).foldl max 0
  (vals.map Prod.fst).sum - (if t = 31 then 0 else loss)

private def many (t m : Nat) : Bool :=
  let n := if t = 31 then 36 else 38
  let rhs := worst t (ranks t n) (fun _ d => first n m d)
  ((t-1)/2 * choose n m : Nat) < rhs

private def high (t n : Nat) : Bool :=
  let s := n-1
  let m := if t = 31 then n-10-(n-30)/3 else n-11-(n-32)/3
  let rs := ranks t n
  let ds := rs.map (raised t)
  let total := worst t rs (fun _ d => first s m d)
  let removed := (ds.map (first s m)).foldl max 0
  let gains := ds.map (gain s m)
  -- Any 19 gains have sum at least 19h minus all positive shortfalls.
  let lower := gains.map fun (h : Nat) => ((19*h : Nat) : Int) - (((gains.map fun (g : Nat) => h-g).sum : Nat) : Int)
  (rs.all fun r => gain s m (degree r) ≥ gain s m (raised t r)) &&
    (((t-1)/2 * choose s m : Nat) : Int) + removed < total + lower.foldl max 0

-- The interval endpoints are in hundredths. hi=0 denotes infinity, with
-- multiplier zero. All weights, including beta, are in millionths.
private structure Cert where
  lo : Nat
  hi : Nat
  beta : Nat
  a : Array Int
  b : Array Nat
  anchor : Array Nat

private def cert0 : Cert :=
  ⟨0, 15, 355770,
   #[7356, 8893, 8375, 7026, 3936, 1270, -1801, -6888, -8428, -3899, -1650, -2315, 151, 27, -387, -321, -86],
   #[0, 0, 0, 43, 418, 577, 763, 1174, 1097, 495, 203, 224, 0, 0, 28, 20, 0],
   #[0, 0, 0, 0, 0, 0, 0, 0, 2405, 21560, 33375, 31656, 47546, 47658, 44806, 45281, 46695]⟩

private def cert1 : Cert :=
  ⟨15, 0, 0,
   #[6768, 8418, 8301, 6854, 4101, 1069, -1647, -5196, 502, 559, 507, 145, -11, -75, -95, -96, -91],
   #[0, 0, 0, 95, 404, 626, 729, 945, 116, 42, 0, 0, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 4406, 30393, 38149, 42135, 42232, 42438, 42602, 42723, 42812, 42880]⟩

private def cert2 : Cert :=
  ⟨0, 0, 0,
   #[6462, 7233, 6693, 5205, 2970, 848, -1422, -5720, -4756, -3367, -2047, -1069, -107, -198, -283, -225, -221],
   #[0, 0, 0, 135, 346, 472, 587, 944, 663, 385, 213, 100, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 0, 10082, 17920, 26780, 34035, 41033, 40144, 39740, 40235, 40418]⟩

private def cert3 : Cert :=
  ⟨0, 0, 0,
   #[6619, 7673, 7057, 6113, 3658, 1184, -1283, -5337, -5792, -4027, -2338, -1918, -129, -120, -108, -315, -202],
   #[0, 0, 0, 0, 288, 476, 622, 943, 790, 482, 240, 175, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 0, 5850, 16079, 24998, 29464, 41119, 43002, 43996, 40673, 42437]⟩

private def small0 : Cert :=
  ⟨0, 16, 374756,
   #[7733, 9857, 9387, 8171, 4533, 1282, -2306, -7961, -10408, -4339, -788, -738, -739, -90, -207, -191, -202],
   #[0, 0, 0, 0, 458, 682, 899, 1344, 1327, 571, 152, 96, 69, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 0, 0, 23361, 40326, 43035, 44229, 48589, 48113, 48317, 48284]⟩

private def small1 : Cert :=
  ⟨16, 0, 0,
   #[6776, 9253, 9167, 7958, 4461, 1340, -2120, -4142, -57, 964, 596, 340, 124, -306, -304, -220, -250],
   #[0, 0, 0, 62, 485, 668, 864, 864, 217, 3, 0, 0, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 9888, 30363, 39895, 42286, 44236, 44693, 41130, 41357, 42315, 41840]⟩

private def small2 : Cert :=
  ⟨0, 0, 0,
   #[6594, 7998, 7364, 5850, 3206, 912, -1756, -3463, -1716, -996, -566, 92, -43, -161, -126, -129, -130],
   #[0, 0, 0, 176, 428, 540, 675, 680, 332, 148, 80, 0, 0, 0, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 9502, 22928, 29869, 35871, 41408, 41408, 41030, 41408, 41483, 41517]⟩

private def small3 : Cert :=
  ⟨0, 0, 0,
   #[7474, 9494, 9241, 8195, 4672, 1654, -1858, -3584, -8091, -2343, -2330, -954, -974, -221, 44, -11, -33],
   #[0, 0, 0, 0, 432, 629, 852, 820, 1113, 361, 282, 119, 96, 27, 0, 0, 0],
   #[0, 0, 0, 0, 0, 0, 0, 10241, 6289, 28274, 31655, 39715, 41056, 46273, 48524, 48263, 48296]⟩

private def terms (n k : Nat) : Array Int :=
  ((List.range (n+1)).map fun h => (choose (n-h) k : Int)).toArray

private def sample (t n : Nat) :=
  if t = 31 then (if n = 30 then 20 else n-11) else (if n = 32 then 21 else n-12)

private def edges (t n : Nat) (cert : Cert) : Bool :=
  let m := sample t n
  let f := m
  let z : Int := choose n m
  let w : Int := choose (n-1) f
  let p := terms n (n-m-1)
  let q := terms n (n-m-2)
  let g := ((List.range (18 + 1)).map fun d => (gain (n-1) f d : Int)).toArray
  (List.range' 2 (18 - 1)).all fun d =>
    (List.range' d (18 + 1 - d)).all fun e =>
      (List.range' 1 (d-1)).all fun c =>
        let h := d+e-c
        if h > n then true else
        let r : Int := 2*(d-1)*(e-1)
        let u : Int := (d-1-c)*(e-1-c)*(d+e-2)
        let wt := cert.a[d-2]! + cert.a[e-2]! + (c : Int) * (cert.b[d-2]! + cert.b[e-2]! : Nat)
        let extra := (cert.anchor[d-2]! : Int)*g[e]! + (cert.anchor[e-2]! : Int)*g[d]!
        wt*z*w*r ≤ 1000000*w*(r*p[h]! + u*q[h]!) + z*r*extra

-- Scale each vertex contribution by 100 * 10^6 * Z * W. The loss beta*(B+H)
-- goes on the right once, after taking the minimum at each rank.
private def total (t n : Nat) (cert : Cert) : Bool :=
  let m := sample t n
  let f := m
  let threshold : Int := (t-1)/2
  let z : Int := choose n m
  let w : Int := choose (n-1) f
  let a := ((List.range (18 + 1)).map fun d => (first (n-1) f d : Int)).toArray

  let rs := ranks t n
  let base := worst t rs (fun _ d => a[d]!)
  let beta : Int := cert.beta
  let q := ((List.range 19).map fun d => (first n m d : Int)).toArray
  let value := fun (r low : Nat) =>
    let options := (List.range' low (19-low)).map fun (d : Nat) =>
      let endpoint := (d : Int)*cert.a[d-2]! + 2*(r : Int)*cert.b[d-2]!
      let penalty := (cert.anchor[d-2]! : Int)*(100*(base - threshold*w - a[d]!) + cert.lo*w)
      100000000*w*q[d]! + z*(100*w*endpoint + penalty + 100*beta*a[d]!)
    options.foldl min (100000000*z*w)
  z*(threshold*100000000*w + beta*(100*base+cert.hi*w)) < worst t rs value

private def check (t n : Nat) (c : Cert) : Bool :=
  c.a.size == 17 && c.b.size == c.a.size && c.anchor.size == c.a.size &&
    (c.hi != 0 || c.beta == 0) && edges t n c && total t n c

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem t31_dense : (List.range' 4 5).all dense = true := by decide +kernel

theorem t31_direct :
    many 31 22 = true ∧ (List.range' 30 6).all (high 31) = true := by decide +kernel

theorem t31_intervals :
    [small0,small1,small2,small3].map (fun c => (c.lo, c.hi)) =
      [(0,16),(16,0),(0,0),(0,0)] := by decide +kernel

theorem t31_first : [small0,small1].all (check 31 30) = true := by decide +kernel
theorem t31_mid : (List.range' 31 2).all (fun n => check 31 n small2) = true := by decide +kernel
theorem t31_rest : (List.range' 33 3).all (fun n => check 31 n small3) = true := by decide +kernel

theorem direct :
    many 33 23 = true ∧ many 35 24 = true ∧
    (List.range' 32 6).all (high 33) = true ∧
    (List.range' 34 4).all (high 35) = true := by decide +kernel

theorem intervals :
    [cert0,cert1,cert2,cert3].map (fun c => (c.lo, c.hi)) =
      [(0,15),(15,0),(0,0),(0,0)] := by decide +kernel

theorem t33_first : [cert0,cert1].all (check 33 32) = true := by decide +kernel
theorem t33_rest : (List.range' 33 5).all (fun n => check 33 n cert2) = true := by decide +kernel
theorem t35 : (List.range' 34 4).all (fun n => check 35 n cert3) = true := by decide +kernel

end ConjectureLab.T35Sampling

#print axioms ConjectureLab.T35Sampling.direct
#print axioms ConjectureLab.T35Sampling.intervals
#print axioms ConjectureLab.T35Sampling.t33_first
#print axioms ConjectureLab.T35Sampling.t33_rest
#print axioms ConjectureLab.T35Sampling.t35
#print axioms ConjectureLab.T35Sampling.t31_dense
#print axioms ConjectureLab.T35Sampling.t31_direct
#print axioms ConjectureLab.T35Sampling.t31_intervals
#print axioms ConjectureLab.T35Sampling.t31_first
#print axioms ConjectureLab.T35Sampling.t31_mid
#print axioms ConjectureLab.T35Sampling.t31_rest
