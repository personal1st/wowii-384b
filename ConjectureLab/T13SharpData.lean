module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears

namespace ConjectureLab.T13Sharp

open Finset T11Ears

/-- Adjacency of the 13-vertex equality example, in the order of sharp.json. -/
public def adjacent (a b : Fin 13) : Bool :=
  (#[128, 2176, 832, 5392, 6184, 7184, 7428, 7683, 6732, 7556, 6888, 6130, 4088] : Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 13) : Prop := adjacent a b = true

public theorem simple : (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
public theorem diversity : (univ.image (trianglesAt Edge)).card = 13 := by
  decide +kernel

public theorem witness : Removable Edge ({1, 2, 3, 4, 5, 6, 10} : Finset (Fin 13)) := by
  unfold Removable
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checked_eight :
    ∀ S ∈ (univ : Finset (Fin 13)).powersetCard 8, ¬ Removable Edge S := by
  unfold Removable
  decide +kernel

public theorem upper (S : Finset (Fin 13)) (hS : Removable Edge S) : S.card ≤ 7 := by
  by_contra! big
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq (show 8 ≤ S.card by omega)
  apply checked_eight T (mem_powersetCard.mpr ⟨subset_univ T, card⟩)
  intro v hv
  apply (hS v (sub hv)).trans (card_le_card ?_)
  intro w hw
  obtain ⟨edge, outside⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨edge, fun inside => outside (sub inside)⟩

/-- Every vertex is within two edges of vertex seven. -/
public theorem near (v : Fin 13) : 7 = v ∨ Edge 7 v ∨ ∃ w, Edge 7 w ∧ Edge w v := by
  have all : ∀ x : Fin 13, 7 = x ∨ Edge 7 x ∨ ∃ w, Edge 7 w ∧ Edge w x := by decide +kernel
  exact all v

end ConjectureLab.T13Sharp
