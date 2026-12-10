module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears
import all ConjectureLab.T17SharpData

namespace ConjectureLab.Q9M27Example

open Finset T11Ears

public def adjacent (a b : Fin 17) : Bool :=
  (#[65536, 49216, 88768, 65792, 1312, 66832, 48646, 43012, 83000,
     56388, 119664, 127684, 126532, 121024, 114438, 97986, 64813] :
    Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 17) : Prop := adjacent a b = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem example_in_branch :
    (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) ∧
    (∀ v : Fin 17, 12 = v ∨ Edge 12 v ∨ ∃ w, Edge 12 w ∧ Edge w v) ∧
    (univ.filter (Edge 12)).card = 9 ∧ trianglesAt Edge 12 = 27 ∧
    (∀ a : Fin 17, a ≠ 12 → trianglesAt Edge a < 27) ∧
    (univ.image (trianglesAt Edge)).card = 17 ∧
    Removable Edge ({1,2,3,4,5,6,7,9,11,12} : Finset (Fin 17)) := by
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

end ConjectureLab.Q9M27Example

#print axioms ConjectureLab.Q9M27Example.example_in_branch
#print axioms ConjectureLab.Q9M27Example.upper
