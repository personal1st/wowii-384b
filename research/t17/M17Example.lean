module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears
import all ConjectureLab.T17SharpData

namespace ConjectureLab.T17M17Example

open Finset T11Ears

/-- Vertex 14 is the maximum-count vertex, and vertex 0 is the leaf. -/
public def adjacent (a b : Fin 17) : Bool :=
  (#[65536, 34816, 12416, 66848, 67072, 1800, 30720, 55300, 76840,
     123952, 68408, 62914, 125124, 88900, 113344, 88706, 63257] :
    Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 17) : Prop := adjacent a b = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem example_in_branch :
    (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) ∧
    (∀ v : Fin 17, 16 = v ∨ Edge 16 v ∨ ∃ w, Edge 16 w ∧ Edge w v) ∧
    (univ.filter (Edge 14)).card = 8 ∧ trianglesAt Edge 14 = 17 ∧
    (∀ a : Fin 17, a ≠ 14 → trianglesAt Edge a < 17) ∧
    (univ.image (trianglesAt Edge)).card = 17 ∧
    Removable Edge ({1,2,3,4,5,6,7,8,14} : Finset (Fin 17)) := by
  unfold Removable
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem checked_ten :
    ∀ S ∈ (univ : Finset (Fin 17)).powersetCard 10, ¬ Removable Edge S := by
  unfold Removable
  decide +kernel

public theorem upper (S : Finset (Fin 17)) (hS : Removable Edge S) : S.card ≤ 9 :=
  upper_of_checked Edge 9 checked_ten S hS

end ConjectureLab.T17M17Example

#print axioms ConjectureLab.T17M17Example.example_in_branch
#print axioms ConjectureLab.T17M17Example.upper
