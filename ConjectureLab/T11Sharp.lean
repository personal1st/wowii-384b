module

public import ConjectureLab.T11SharpData
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace ConjectureLab.T11Sharp

open Finset T11Ears

public def graph : SimpleGraph (Fin 11) where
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

/-- In this connected 11-vertex graph all triangle counts differ, and six is
the greatest cardinality of a removable vertex set. -/
public theorem sharp : graph.Connected ∧ (univ.image (trianglesAt Edge)).card = 11 ∧
    (∃ S : Finset (Fin 11), S.card = 6 ∧ Removable Edge S) ∧
    (∀ S : Finset (Fin 11), Removable Edge S → S.card ≤ 6) :=
  ⟨connected, diversity, ⟨{1, 2, 3, 4, 5, 6}, by decide, witness⟩, upper⟩

end ConjectureLab.T11Sharp
