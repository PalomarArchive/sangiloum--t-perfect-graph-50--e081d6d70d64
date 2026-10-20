module
public import TPerfect.IsTPerfect
public import TPerfect.TContraction
import TPerfect.Internal.TContractionLiftFeasible
import TPerfect.Internal.TContractionStableHull
import TPerfect.Internal.StableSetPolytopeSubsetTStableSetPolytope

/-! T-perfectness of the actual stable-neighborhood contraction,
the source manuscript. -/
public section
namespace TPerfect.Internal

/-- Stable-neighborhood contraction preserves t-perfection. -/
theorem isTPerfect_tContraction {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (hG : IsTPerfect G) :
    letI := Fintype.ofFinite (Quotient (closedStarSetoid G v))
    IsTPerfect (tContraction G v hs) := by
  classical
  letI := Fintype.ofFinite (Quotient (closedStarSetoid G v))
  change stableSetPolytope (tContraction G v hs) = tStableSetPolytope (tContraction G v hs)
  apply Set.Subset.antisymm
  · exact fun _ hx => stableSetPolytope_subset_tStableSetPolytope _ hx
  · intro x hx
    have hy := tContractionLift_mem_tStableSetPolytope G v hs x hx
    rw [← show stableSetPolytope G = tStableSetPolytope G from hG] at hy
    exact tContraction_mem_stableSetPolytope_of_lift G v hs x hy

end TPerfect.Internal
end
