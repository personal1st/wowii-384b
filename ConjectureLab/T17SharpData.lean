module

public import ConjectureLab.T11Ears
import all ConjectureLab.T11Ears

namespace ConjectureLab

open Finset T11Ears

private theorem upper_of_checked {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) [DecidableRel E] (k : ℕ)
    (checked : ∀ T ∈ (univ : Finset V).powersetCard (k + 1), ¬ Removable E T)
    (S : Finset V) (hS : Removable E S) : S.card ≤ k := by
  by_contra! big
  obtain ⟨T, sub, card⟩ := exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  apply checked T (mem_powersetCard.mpr ⟨subset_univ T, card⟩)
  intro v hv
  apply (hS v (sub hv)).trans (card_le_card ?_)
  intro w hw
  obtain ⟨edge, outside⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨edge, fun inside => outside (sub inside)⟩

namespace T17Sharp

/-- Adjacency in the vertex order of sharp.json. -/
public def adjacent (a b : Fin 17) : Bool :=
  (#[65536, 18432, 36992, 66816, 66336, 67088, 61440, 59396, 107544, 85040, 119592, 127618, 126020, 121280, 114370, 97732, 65337] : Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 17) : Prop := adjacent a b = true

public theorem simple : (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
public theorem diversity : (univ.image (trianglesAt Edge)).card = 17 := by
  decide +kernel

public theorem witness : Removable Edge ({1, 2, 3, 4, 5, 6, 7, 8, 13} : Finset (Fin 17)) := by
  unfold Removable
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 120000000 in
private theorem checked_next :
    ∀ S ∈ (univ : Finset (Fin 17)).powersetCard 10, ¬ Removable Edge S := by
  unfold Removable
  decide +kernel

public theorem upper (S : Finset (Fin 17)) (hS : Removable Edge S) : S.card ≤ 9 :=
  upper_of_checked Edge 9 checked_next S hS

public theorem near (v : Fin 17) : 16 = v ∨ Edge 16 v ∨ ∃ w, Edge 16 w ∧ Edge w v := by
  have all : ∀ x : Fin 17, 16 = x ∨ Edge 16 x ∨ ∃ w, Edge 16 w ∧ Edge w x := by decide +kernel
  exact all v

end T17Sharp

end ConjectureLab
