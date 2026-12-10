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

namespace T15Sharp

/-- Adjacency in the vertex order of sharp.json. -/
public def adjacent (a b : Fin 15) : Bool :=
  (#[8192, 10240, 9344, 20736, 4896, 21008, 26752, 30788, 31768, 31792, 31492, 26562, 26552, 24519, 16360] : Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 15) : Prop := adjacent a b = true

public theorem simple : (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
public theorem diversity : (univ.image (trianglesAt Edge)).card = 15 := by
  decide +kernel

public theorem witness : Removable Edge ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 15)) := by
  unfold Removable
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checked_next :
    ∀ S ∈ (univ : Finset (Fin 15)).powersetCard 9, ¬ Removable Edge S := by
  unfold Removable
  decide +kernel

public theorem upper (S : Finset (Fin 15)) (hS : Removable Edge S) : S.card ≤ 8 :=
  upper_of_checked Edge 8 checked_next S hS

public theorem near (v : Fin 15) : 13 = v ∨ Edge 13 v ∨ ∃ w, Edge 13 w ∧ Edge w v := by
  have all : ∀ x : Fin 15, 13 = x ∨ Edge 13 x ∨ ∃ w, Edge 13 w ∧ Edge w x := by decide +kernel
  exact all v

end T15Sharp

namespace T15Threshold

/-- Adjacency in the vertex order of threshold14.json. -/
public def adjacent (a b : Fin 14) : Bool :=
  (#[512, 2176, 4368, 2592, 13316, 2696, 13568, 11810, 13892, 14761, 14800, 13994, 12116, 8144] : Array Nat)[a.val]!.testBit b.val

public abbrev Edge (a b : Fin 14) : Prop := adjacent a b = true

public theorem simple : (∀ a b, Edge a b ↔ Edge b a) ∧ (∀ a, ¬ Edge a a) := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
public theorem diversity : (univ.image (trianglesAt Edge)).card = 14 := by
  decide +kernel

public theorem witness : Removable Edge ({1, 2, 3, 4, 5, 6, 10} : Finset (Fin 14)) := by
  unfold Removable
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checked_next :
    ∀ S ∈ (univ : Finset (Fin 14)).powersetCard 8, ¬ Removable Edge S := by
  unfold Removable
  decide +kernel

public theorem upper (S : Finset (Fin 14)) (hS : Removable Edge S) : S.card ≤ 7 :=
  upper_of_checked Edge 7 checked_next S hS

public theorem near (v : Fin 14) : 9 = v ∨ Edge 9 v ∨ ∃ w, Edge 9 w ∧ Edge w v := by
  have all : ∀ x : Fin 14, 9 = x ∨ Edge 9 x ∨ ∃ w, Edge 9 w ∧ Edge w x := by decide +kernel
  exact all v

end T15Threshold

end ConjectureLab
