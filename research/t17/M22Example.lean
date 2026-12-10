module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears

namespace ConjectureLab.T17M22Example

open Finset T11Ears

/-- Vertex order of m22_audit_control.json, with centre 8 and leaf 16. -/
public def adjacent (a b : Fin 17) : Bool :=
  (#[100734,22513,40945,2033,27023,33231,431,4478,255,7182,2574,1557,646,16400,8210,37,1] :
    Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 17) : Prop := adjacent a b = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem example_in_branch :
    (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) ∧
    (univ.filter (Edge 8)).card = 8 ∧ trianglesAt Edge 8 = 22 ∧
    (∀ a : Fin 17, a ≠ 8 → trianglesAt Edge a < 22) ∧
    (univ.image (trianglesAt Edge)).card = 17 ∧
    Removable Edge ({0,1,2,4,5,6,7,9,10} : Finset (Fin 17)) ∧
    Removable Edge ({0,1,3,4,6,7,8,10,11,12,15} : Finset (Fin 17)) := by
  unfold Removable
  decide +kernel

end ConjectureLab.T17M22Example

#print axioms ConjectureLab.T17M22Example.example_in_branch
