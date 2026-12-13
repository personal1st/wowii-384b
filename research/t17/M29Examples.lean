module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears
import all ConjectureLab.T17SharpData

namespace ConjectureLab.M29Examples

open Finset T11Ears

public inductive Case where
  | q10 | q11 | q12

public def rows : Case → Array Nat
  | .q10 => #[65536,18432,36992,66816,66336,67088,61440,59396,130072,97328,
              111400,127874,126788,122816,48066,97732,48953]
  | .q11 => #[65536,18432,36992,66816,66336,67088,61440,59396,103448,123952,
              125736,128130,125252,122560,114370,98244,65337]
  | .q12 => #[65536,18432,36992,66816,66336,67088,61440,59396,111640,91184,
              129832,128130,126276,122816,114370,97732,65337]

public abbrev Edge (c : Case) (a b : Fin 17) : Prop :=
  ((rows c)[a.val]!).testBit b.val = true

public def degree : Case → Nat
  | .q10 => 10
  | .q11 => 11
  | .q12 => 12

public def apex : Case → Fin 17
  | .q10 => 13
  | .q11 => 15
  | .q12 => 16

public def witness : Finset (Fin 17) := {1,2,3,4,5,6,7,8,13}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem examples_in_branch (c : Case) :
    (∀ a b, Edge c a b ↔ Edge c b a) ∧ (∀ a, ¬ Edge c a a) ∧
    (∀ v : Fin 17, 16 = v ∨ Edge c 16 v ∨ ∃ w, Edge c 16 w ∧ Edge c w v) ∧
    (univ.filter (Edge c (apex c))).card = degree c ∧ trianglesAt (Edge c) (apex c) = 29 ∧
    (∀ a : Fin 17, a ≠ apex c → trianglesAt (Edge c) a < 29) ∧
    (univ.image (trianglesAt (Edge c))).card = 17 ∧
    witness.card = 9 ∧ Removable (Edge c) witness := by
  unfold Removable
  cases c <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem checked_next (c : Case) :
    ∀ S ∈ (univ : Finset (Fin 17)).powersetCard 10, ¬ Removable (Edge c) S := by
  unfold Removable
  cases c <;> decide +kernel

public theorem upper (c : Case) (S : Finset (Fin 17)) (hS : Removable (Edge c) S) :
    S.card ≤ 9 :=
  upper_of_checked (Edge c) 9 (checked_next c) S hS

end ConjectureLab.M29Examples

#print axioms ConjectureLab.M29Examples.examples_in_branch
#print axioms ConjectureLab.M29Examples.upper
