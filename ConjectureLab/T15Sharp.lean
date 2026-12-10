module

public import ConjectureLab.T15SharpData
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace ConjectureLab

open Finset T11Ears

namespace T15Sharp

public def graph : SimpleGraph (Fin 15) where
  Adj := Edge
  symm := ⟨fun a b => (simple.1 a b).mp⟩
  loopless := ⟨simple.2⟩

/-- Vertex 13 reaches every vertex in at most two steps. -/
public theorem connected : graph.Connected := by
  refine (graph.connected_iff_exists_forall_reachable).mpr ⟨13, fun v => ?_⟩
  rcases near v with rfl | edge | ⟨w, e, f⟩
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (G := graph) edge
  · exact (SimpleGraph.Adj.reachable (G := graph) e).trans
      (SimpleGraph.Adj.reachable (G := graph) f)

/-- This graph has 15 distinct triangle counts and removable number 8. -/
public theorem sharp : graph.Connected ∧ (univ.image (trianglesAt Edge)).card = 15 ∧
    (∃ S : Finset (Fin 15), S.card = 8 ∧ Removable Edge S) ∧
    (∀ S : Finset (Fin 15), Removable Edge S → S.card ≤ 8) :=
  ⟨connected, diversity, ⟨{1, 2, 3, 4, 5, 6, 7, 8}, by decide, witness⟩, upper⟩

end T15Sharp

namespace T15Threshold

public def graph : SimpleGraph (Fin 14) where
  Adj := Edge
  symm := ⟨fun a b => (simple.1 a b).mp⟩
  loopless := ⟨simple.2⟩

/-- Vertex 9 reaches every vertex in at most two steps. -/
public theorem connected : graph.Connected := by
  refine (graph.connected_iff_exists_forall_reachable).mpr ⟨9, fun v => ?_⟩
  rcases near v with rfl | edge | ⟨w, e, f⟩
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (G := graph) edge
  · exact (SimpleGraph.Adj.reachable (G := graph) e).trans
      (SimpleGraph.Adj.reachable (G := graph) f)

/-- This graph has 14 distinct triangle counts and removable number 7. -/
public theorem sharp : graph.Connected ∧ (univ.image (trianglesAt Edge)).card = 14 ∧
    (∃ S : Finset (Fin 14), S.card = 7 ∧ Removable Edge S) ∧
    (∀ S : Finset (Fin 14), Removable Edge S → S.card ≤ 7) :=
  ⟨connected, diversity, ⟨{1, 2, 3, 4, 5, 6, 10}, by decide, witness⟩, upper⟩

end T15Threshold

end ConjectureLab
