import Std

namespace ConjectureLab.Anchor

/-- Order of the columns is O, M, D, E, EE.
The impossible EE entry at g=4 is given a vacuous bound of one. -/
def rows : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(3,1,0,0,1,1), (4,1,0,0,1,1), (5,1,0,0,1,1), (6,1,0,0,1,2),
   (7,1,1,1,2,2), (8,2,1,2,2,3), (9,3,2,3,3,4)]

/-- Check every entry against the threshold, leaving only the indicated
equality cases to the combinatorial arguments. -/
def checkRow (k : Nat) (r : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (g, o, m, d, e, ee) := r
  let t := 2*k-g+1
  let bounds := [3*(k-o)/2, 1+3*(k-1-m)/2, (3*(k-d)+1)/2,
                 3*(k-e)/2+1, 3*(k-ee)/2+2]
  let tight := (List.range 5).filter fun i => bounds[i]? == some t
  let allowed :=
    if g == 6 && (k == 10 || k == 11) then [2]
    else if g == 7 && k == 10 then [2,4]
    else if g == 8 && k == 10 then [1,3]
    else []
  bounds.all (fun b => b <= t) && tight == allowed

theorem table : ([10,11,12,13,14] : List Nat).all
    (fun k => rows.all (checkRow k)) = true := by decide

/-- For a component of size s ≥ 2 with two marks, the excess is one.
At most one singleton may have two marks. Count by sizes only. -/
theorem forest_counts (n j p single double big : Nat)
    (parts : j = single + double + big)
    (size : single + 2*double + 3*big ≤ n)
    (marks : p ≤ single + 1 + 2*double + 2*big)
    (marks' : p ≤ 2*j)
    (sat : p = j + (n+1)/2) :
    (n = 7 ∨ n = 9) → single = 1 ∧ big = 0 ∧ 2*double+1 = n ∧ p = 2*j := by
  omega

theorem forest_eight (j p single double big : Nat)
    (parts : j = single + double + big)
    (size : single + 2*double + 3*big ≤ 8)
    (exactSize : big = 0 → single + 2*double = 8)
    (marks : p ≤ single + 1 + 2*double + 2*big)
    (marks' : p ≤ 2*j) (sat : p = j + 4) :
    (single = 0 ∧ double = 4 ∧ big = 0) ∨
    (single = 2 ∧ double = 3 ∧ big = 0) ∨
    (single = 1 ∧ double = 2 ∧ big = 1) := by
  omega

#print axioms table
#print axioms forest_counts
#print axioms forest_eight

end ConjectureLab.Anchor
