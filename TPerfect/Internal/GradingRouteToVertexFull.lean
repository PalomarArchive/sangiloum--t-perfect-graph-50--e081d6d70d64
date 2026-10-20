/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.Internal.GradingRouteCover
public import TPerfect.Internal.GradingRouteLaterAnticomplete
public import TPerfect.Internal.GradingRouteCoverAnticomplete
public import TPerfect.Internal.GradingRouteLocation
public import TPerfect.Internal.GradingRouteNestedCovers
public import TPerfect.Internal.GradingRouteOldAnchorExcluded

/-! Ordinary full provider for Route to a vertex, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Assemble all six Route-to-a-vertex clauses for one fixed route. -/
theorem grading_route_to_vertex_full {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    let R := gradingRoute G B C q hs L W P z
    let Z : Set V := {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
      wF.val = w ∧ grading_earlier G B C q hs L z wF}
    let Bz := gradingRetainedCover G B C q hs L z
    ((∀ w ∈ Z, ∀ b ∈ B, G.Adj b w → b ∈ Bz) ∧ covers G Bz Z) ∧
    (∀ w ∈ Z, ∀ x ∈ ({v : V | v ∈ R.support} \ {z.val}), ¬ G.Adj w x) ∧
    (∀ b ∈ Bz, ∀ x ∈ ({v : V | v ∈ R.support} \ closedBall G z.val 2),
      ¬ G.Adj b x) ∧
    (({v : V | v ∈ R.support} ∩ Z = ∅) ∧
      (is_plain G B C q hs z →
        {v : V | v ∈ R.support} \ (C ∪ {q}) = ∅) ∧
      ((hk : is_keyed G B C q hs z) →
        let b := keyWitness G B C q hs L W z hk
        ({v : V | v ∈ R.support} \ (C ∪ {q}) = {b}) ∧
          b ∈ (G.neighborSet z.val ∩ B) \ (Bz ∪ closedBall G q 4))) ∧
    (∀ z' : {z' : V // z' ∈ C ∧ 5 < G.edist q z'},
      grading_earlier G B C q hs L z z' →
        gradingRetainedCover G B C q hs L z' ⊆ Bz) ∧
    q ∉ Bz := by
  exact ⟨grading_route_cover G B C q hs L z,
    grading_route_later_anticomplete G B C q hs L W P z,
    grading_route_cover_anticomplete G B C q hs L W P z,
    grading_route_location G B C q hs L W P z,
    grading_route_nested_covers G B C q hs L z,
    grading_route_old_anchor_excluded G B C q hs L z⟩

end TPerfect.Internal
end
