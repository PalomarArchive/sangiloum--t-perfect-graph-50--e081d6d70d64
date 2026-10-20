/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.Internal.GradingRoutePlain
public import TPerfect.Internal.GradingRouteKeyed

/-! Full Routes assembly from the independently audited plain and keyed cases.
The listing, witness family and prefix family are fixed throughout. -/

public section
namespace TPerfect.Internal

/-- The fixed route is induced, with the plain and keyed properties of Routes. -/
theorem grading_routes_full {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    (gradingRoute G B C q hs L W P z).IsPath ∧
    (gradingRoute G B C q hs L W P z).toSubgraph.IsInduced ∧
    ((hp : is_plain G B C q hs z) →
      (∀ x : V, x ∈ (gradingRoute G B C q hs L W P z).support → x ≠ z.val →
        ∃ i : Fin L.length, (L.enumeration i).val.val = x ∧
          i ≤ parentIndex G B C q hs L z hp ∧
          internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤
            internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 1) ∧
      (∀ x : ↥(C ∪ {q}),
        internalDepth G C q hs.2.2.2 x ≤
          internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 2 →
        ¬ G.Adj z.val x.val)) ∧
    ((hk : is_keyed G B C q hs z) →
      (∀ x : V,
        x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
          (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).support →
        ∃ i : Fin L.length, (L.enumeration i).val.val = x ∧
          i ≤ keyIndex G B C q hs L z hk ∧
          internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤
            keyDepth G B C q hs L z hk) ∧
      (∀ x : V,
        x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
          (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).support →
        (G.Adj x (keyWitness G B C q hs L W z hk) ↔
          x = (keyVertex G B C q hs L z hk).val)) ∧
      (∀ x : V,
        x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
          (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).support →
        ¬ G.Adj z.val x) ∧
      5 ≤ G.dist q (keyWitness G B C q hs L W z hk) ∧
      4 ≤ keyDepth G B C q hs L z hk) :=
by
  classical
  have hroute : (gradingRoute G B C q hs L W P z).IsPath ∧
      (gradingRoute G B C q hs L W P z).toSubgraph.IsInduced := by
    by_cases hp : is_plain G B C q hs z
    · exact grading_route_plain_isPath_and_isInduced G B C q hs L W P z hp
    · exact grading_route_keyed_isPath_and_isInduced G B C q hs L W P z hp
  refine ⟨hroute.1, hroute.2, ?_, ?_⟩
  · intro hp
    refine ⟨?_, ?_⟩
    · exact grading_route_plain_support_listed G B C q hs L W P z hp
    · intro x hx hxz
      exact grading_route_plain_no_neighbor_of_depth_le G B C q hs L z hp x hx
        (G.symm hxz)
  · intro hk
    have hbounds := grading_route_keyed_witness_dist_and_depth_ge G B C q hs L W P z hk
    refine ⟨?_, ?_, ?_, hbounds.1, hbounds.2⟩
    · exact grading_route_keyed_prefix_listed G B C q hs L P z hk
    · exact grading_route_keyed_witness_neighbor_iff G B C q hs L W P z hk
    · intro x hx hxz
      exact grading_route_keyed_no_prefix_neighbor G B C q hs L P z hk x hx
        (G.symm hxz)

end TPerfect.Internal
