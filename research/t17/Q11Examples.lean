module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears
import all ConjectureLab.T17SharpData

namespace ConjectureLab.Q11Examples

open Finset T11Ears

public inductive Case where
  | m30 | m31 | m32 | m33 | m34 | m35

public def rows : Case → Array Nat
  | .m30 => #[65536,18432,36992,66816,66336,67088,61440,59396,111640,107568,
              129832,128130,126276,122816,113858,98244,65337]
  | .m31 => #[65536,18432,36992,66816,66336,67088,61440,59396,111640,123952,
              129832,128130,126276,122816,114370,98244,65337]
  | .m32 => #[65536,18432,36992,66816,66336,67088,61440,59396,130072,111664,
              129832,128386,61252,122816,114114,98244,61241]
  | .m33 => #[65536,18432,36992,66816,66336,67088,61440,59396,130072,130096,
              111400,127874,126788,122816,113602,98244,65337]
  | .m34 => #[65536,18432,38016,66816,66336,67344,61440,59396,130104,130096,
              111404,127874,126788,122816,113602,98244,65337]
  | .m35 => #[65536,18432,36992,66816,66336,67088,61824,59460,130136,130096,
              111400,127874,126788,122816,113602,98244,65337]

public abbrev Edge (c : Case) (a b : Fin 17) : Prop :=
  ((rows c)[a.val]!).testBit b.val = true

public def maximumCount : Case → Nat
  | .m30 => 30
  | .m31 => 31
  | .m32 => 32
  | .m33 => 33
  | .m34 => 34
  | .m35 => 35

public def rank : Case → Nat
  | .m30 | .m31 | .m32 | .m33 => 9
  | .m34 | .m35 => 10

public def witness : Case → Finset (Fin 17)
  | .m30 | .m31 | .m32 | .m33 => {1,2,3,4,5,6,7,8,13}
  | .m34 => {1,2,3,4,5,6,7,8,12,13}
  | .m35 => {1,3,4,5,6,7,9,12,13,15}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem examples_in_branch (c : Case) :
    (∀ a b, Edge c a b ↔ Edge c b a) ∧ (∀ a, ¬ Edge c a a) ∧
    (∀ v : Fin 17, 15 = v ∨ Edge c 15 v ∨ ∃ w, Edge c 15 w ∧ Edge c w v) ∧
    (univ.filter (Edge c 15)).card = 11 ∧ trianglesAt (Edge c) 15 = maximumCount c ∧
    (∀ a : Fin 17, a ≠ 15 → trianglesAt (Edge c) a < maximumCount c) ∧
    (univ.image (trianglesAt (Edge c))).card = 17 ∧
    (witness c).card = rank c ∧ Removable (Edge c) (witness c) := by
  unfold Removable
  cases c <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem checked_next (c : Case) :
    ∀ S ∈ (univ : Finset (Fin 17)).powersetCard (rank c + 1), ¬ Removable (Edge c) S := by
  unfold Removable
  cases c <;> decide +kernel

public theorem upper (c : Case) (S : Finset (Fin 17)) (hS : Removable (Edge c) S) :
    S.card ≤ rank c :=
  upper_of_checked (Edge c) (rank c) (checked_next c) S hS

end ConjectureLab.Q11Examples

#print axioms ConjectureLab.Q11Examples.examples_in_branch
#print axioms ConjectureLab.Q11Examples.upper
