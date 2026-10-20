module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card

/-! A cycle on the support of an ambient induced cycle has exactly its edges. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- Two actual cycles with the same vertex support have the same subgraph when
one is ambient induced. No ambient finiteness assumption is needed. -/
theorem cycle_toSubgraph_eq_of_support {V : Type*} (G : SimpleGraph V)
    {a b : V} (C : G.Walk a a) (D : G.Walk b b)
    (hC : C.IsCycle) (hi : C.toSubgraph.IsInduced) (hD : D.IsCycle)
    (hs : ∀ x, x ∈ C.support ↔ x ∈ D.support) : C.toSubgraph = D.toSubgraph := by
  have hv : C.toSubgraph.verts = D.toSubgraph.verts := Set.ext fun x =>
    C.mem_verts_toSubgraph.trans ((hs x).trans D.mem_verts_toSubgraph.symm)
  have hDC : D.toSubgraph ≤ C.toSubgraph := by
    refine ⟨hv.symm.subset, ?_⟩
    intro x y hxy
    exact hi (hv.symm ▸ hxy.fst_mem) (hv.symm ▸ hxy.snd_mem) hxy.adj_sub
  apply le_antisymm ?_ hDC
  refine ⟨hv.subset, ?_⟩
  intro x y hxy
  have hx : x ∈ C.support := C.mem_verts_toSubgraph.mp hxy.fst_mem
  have he : D.toSubgraph.neighborSet x = C.toSubgraph.neighborSet x :=
    Set.eq_of_subset_of_ncard_le (fun _ hz => hDC.2 hz)
      (by rw [hC.ncard_neighborSet_toSubgraph_eq_two hx,
        hD.ncard_neighborSet_toSubgraph_eq_two ((hs x).mp hx)])
      C.finite_neighborSet_toSubgraph
  change y ∈ D.toSubgraph.neighborSet x
  rw [he]
  exact hxy

/-- Inducedness transfers to an actual cycle with the same support. -/
theorem cycle_isInduced_of_support {V : Type*} (G : SimpleGraph V)
    {a b : V} (C : G.Walk a a) (D : G.Walk b b)
    (hC : C.IsCycle) (hi : C.toSubgraph.IsInduced) (hD : D.IsCycle)
    (hs : ∀ x, x ∈ C.support ↔ x ∈ D.support) : D.toSubgraph.IsInduced := by
  rw [← cycle_toSubgraph_eq_of_support G C D hC hi hD hs]
  exact hi

end TPerfect.Internal
end
