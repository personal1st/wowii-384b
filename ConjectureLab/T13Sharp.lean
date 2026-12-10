module

public import ConjectureLab.T13SharpData
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace ConjectureLab.T13Sharp

open Finset T11Ears

public def graph : SimpleGraph (Fin 13) where
  Adj := Edge
  symm := ⟨fun a b => (simple.1 a b).mp⟩
  loopless := ⟨simple.2⟩

/-- Every vertex is at distance at most two from vertex seven. -/
public theorem connected : graph.Connected := by
  refine (graph.connected_iff_exists_forall_reachable).mpr ⟨7, fun v => ?_⟩
  rcases near v with rfl | edge | ⟨w, e, f⟩
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (G := graph) edge
  · exact (SimpleGraph.Adj.reachable (G := graph) e).trans
      (SimpleGraph.Adj.reachable (G := graph) f)

/-- In this connected 13-vertex graph all triangle counts differ, and seven is
the greatest cardinality of a removable vertex set. -/
public theorem sharp : graph.Connected ∧ (univ.image (trianglesAt Edge)).card = 13 ∧
    (∃ S : Finset (Fin 13), S.card = 7 ∧ Removable Edge S) ∧
    (∀ S : Finset (Fin 13), Removable Edge S → S.card ≤ 7) :=
  ⟨connected, diversity, ⟨{1, 2, 3, 4, 5, 6, 10}, by decide, witness⟩, upper⟩

end ConjectureLab.T13Sharp
