module

public import ConjectureLab.T17SharpData
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace ConjectureLab

open Finset T11Ears

namespace T17Sharp

public def graph : SimpleGraph (Fin 17) where
  Adj := Edge
  symm := ⟨fun a b => (simple.1 a b).mp⟩
  loopless := ⟨simple.2⟩

/-- Vertex 16 reaches every vertex in at most two steps. -/
public theorem connected : graph.Connected := by
  refine (graph.connected_iff_exists_forall_reachable).mpr ⟨16, fun v => ?_⟩
  rcases near v with rfl | edge | ⟨w, e, f⟩
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (G := graph) edge
  · exact (SimpleGraph.Adj.reachable (G := graph) e).trans
      (SimpleGraph.Adj.reachable (G := graph) f)

/-- This graph has 17 distinct triangle counts and removable number 9. -/
public theorem sharp : graph.Connected ∧ (univ.image (trianglesAt Edge)).card = 17 ∧
    (∃ S : Finset (Fin 17), S.card = 9 ∧ Removable Edge S) ∧
    (∀ S : Finset (Fin 17), Removable Edge S → S.card ≤ 9) :=
  ⟨connected, diversity, ⟨{1, 2, 3, 4, 5, 6, 7, 8, 13}, by decide, witness⟩, upper⟩

end T17Sharp

end ConjectureLab
