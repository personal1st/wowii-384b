module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears
import all ConjectureLab.T17SharpData

namespace ConjectureLab.T17M19Example

open Finset T11Ears

/-- Vertex 11 is the maximum-count vertex, and vertex 0 is the leaf. -/
public def adjacent (a b : Fin 17) : Bool :=
  (#[65536, 60100, 8258, 37120, 75008, 66048, 63750, 55298, 104024,
     122146, 66320, 62146, 11208, 120918, 10946, 11210, 10033] :
    Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 17) : Prop := adjacent a b = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem example_in_branch :
    (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) ∧
    (∀ v : Fin 17, 8 = v ∨ Edge 8 v ∨ ∃ w, Edge 8 w ∧ Edge w v) ∧
    (univ.filter (Edge 11)).card = 8 ∧ trianglesAt Edge 11 = 19 ∧
    (∀ a : Fin 17, a ≠ 11 → trianglesAt Edge a < 19) ∧
    (univ.image (trianglesAt Edge)).card = 17 ∧
    Removable Edge ({1,2,3,4,5,7,8,10,11} : Finset (Fin 17)) ∧
    Removable Edge ({1,2,3,4,5,7,8,10,11,14} : Finset (Fin 17)) := by
  unfold Removable
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem checked_eleven :
    ∀ S ∈ (univ : Finset (Fin 17)).powersetCard 11, ¬ Removable Edge S := by
  unfold Removable
  decide +kernel

public theorem upper (S : Finset (Fin 17)) (hS : Removable Edge S) : S.card ≤ 10 :=
  upper_of_checked Edge 10 checked_eleven S hS

end ConjectureLab.T17M19Example

#print axioms ConjectureLab.T17M19Example.example_in_branch
#print axioms ConjectureLab.T17M19Example.upper
