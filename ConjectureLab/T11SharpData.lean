module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears

namespace ConjectureLab.T11Sharp

open Finset T11Ears

/-- Adjacency of the 11-vertex equality example, in the order of sharp.json. -/
public def adjacent (a b : Fin 11) : Bool :=
  (#[128, 640, 1296, 1792, 1572, 1808, 1920, 1859, 1772, 1530, 1020] : Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 11) : Prop := adjacent a b = true

public theorem simple : (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
public theorem diversity : (univ.image (trianglesAt Edge)).card = 11 := by
  decide +kernel

public theorem witness : Removable Edge ({1, 2, 3, 4, 5, 6} : Finset (Fin 11)) := by
  unfold Removable
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checked_bound :
    ∀ S ∈ (univ : Finset (Fin 11)).powerset, S.card ≤ 6 ∨ ¬ Removable Edge S := by
  unfold Removable
  decide +kernel

public theorem upper (S : Finset (Fin 11)) (hS : Removable Edge S) : S.card ≤ 6 :=
  (checked_bound S (mem_powerset.mpr (subset_univ S))).resolve_right (not_not_intro hS)

/-- Every vertex is within two edges of vertex seven. -/
public theorem near (v : Fin 11) : 7 = v ∨ Edge 7 v ∨ ∃ w, Edge 7 w ∧ Edge w v := by
  have all : ∀ x : Fin 11, 7 = x ∨ Edge 7 x ∨ ∃ w, Edge 7 w ∧ Edge w x := by decide +kernel
  exact all v

end ConjectureLab.T11Sharp
