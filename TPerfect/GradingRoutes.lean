/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRoute
public import TPerfect.KeyDepth
import TPerfect.Internal.GradingRoutesFull

public section
namespace TPerfect

/-- The fixed route is induced, with the plain and keyed properties of Routes. -/
theorem grading_routes {V : Type*} [Fintype V]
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
by exact TPerfect.Internal.grading_routes_full G B C q hs L W P z

end TPerfect
end
