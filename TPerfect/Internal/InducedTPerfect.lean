/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.InducedStableSetPolytope
public import TPerfect.Internal.InducedTStableSetExtension
public import TPerfect.Internal.StableSetPolytopeSubsetTStableSetPolytope
public import TPerfect.IsTPerfect

/-! T-perfection is preserved by taking an induced subgraph. -/

public section
namespace TPerfect.Internal
open scoped Classical

/-- The vertex-deletion part of the source's t-minor closure assertion. -/
theorem isTPerfect_induce
    {V : Type*} [Fintype V] (G : SimpleGraph V) (W : Set V)
    (hperfect : TPerfect.IsTPerfect G) :
    TPerfect.IsTPerfect (G.induce W) := by
  change TPerfect.stableSetPolytope (G.induce W) =
    TPerfect.tStableSetPolytope (G.induce W)
  apply Set.Subset.antisymm
  · intro x hx
    exact stableSetPolytope_subset_tStableSetPolytope (G.induce W) hx
  · intro x hx
    have hext : inducedZeroExtension W x ∈ TPerfect.tStableSetPolytope G :=
      tStableSetPolytope_zeroExtension_induce G W x hx
    have hstable : inducedZeroExtension W x ∈ TPerfect.stableSetPolytope G := by
      rw [hperfect]
      exact hext
    have hrestricted := stableSetPolytope_induce_restrict G W hstable
    simpa only [inducedZeroExtension_restrict] using hrestricted

end TPerfect.Internal
