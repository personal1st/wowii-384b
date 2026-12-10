module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears
import all ConjectureLab.T17SharpData

namespace ConjectureLab.T17M20Example

open Finset T11Ears

/-- Vertex 11 is the maximum-count vertex, and vertex 0 is the leaf. -/
public def adjacent (a b : Fin 17) : Bool :=
  (#[65536, 63680, 8256, 67360, 66816, 66056, 63494, 55298, 50200,
     121896, 86808, 62146, 77506, 120902, 44994, 27586, 13881] :
    Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 17) : Prop := adjacent a b = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem example_in_branch :
    (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) ∧
    (∀ v : Fin 17, 16 = v ∨ Edge 16 v ∨ ∃ w, Edge 16 w ∧ Edge w v) ∧
    (univ.filter (Edge 11)).card = 8 ∧ trianglesAt Edge 11 = 20 ∧
    (∀ a : Fin 17, a ≠ 11 → trianglesAt Edge a < 20) ∧
    (univ.image (trianglesAt Edge)).card = 17 ∧
    Removable Edge ({1,2,3,4,5,7,8,11,12} : Finset (Fin 17)) ∧
    Removable Edge ({1,2,3,4,5,10,11,12,14,15} : Finset (Fin 17)) := by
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

end ConjectureLab.T17M20Example

#print axioms ConjectureLab.T17M20Example.example_in_branch
#print axioms ConjectureLab.T17M20Example.upper
