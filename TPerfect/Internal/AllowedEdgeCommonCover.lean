/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRouteToVertex
import TPerfect.Internal.GradingEarlierOfAdj

/-! The common retained cover at the later endpoint, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Adjacent far endpoints are ordered, and the later retained cover lies in the earlier one. -/
theorem grading_common_cover_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (huv : G.Adj u.val v.val) :
    (grading_earlier G B C q hs L u v ∧
      gradingRetainedCover G B C q hs L v ⊆ gradingRetainedCover G B C q hs L u) ∨
    (grading_earlier G B C q hs L v u ∧
      gradingRetainedCover G B C q hs L u ⊆ gradingRetainedCover G B C q hs L v) := by
  obtain huvEarlier | hvuEarlier := grading_earlier_or_earlier_of_adj G B C q hs L W u v huv
  · exact Or.inl ⟨huvEarlier,
      (grading_route_to_vertex G B C q hs L W P u).2.2.2.2.1 v huvEarlier⟩
  · exact Or.inr ⟨hvuEarlier,
      (grading_route_to_vertex G B C q hs L W P v).2.2.2.2.1 u hvuEarlier⟩

/-- Choose the later endpoint with its retained cover contained in both endpoint covers. -/
theorem grading_exists_later_common_cover_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (huv : G.Adj u.val v.val) :
    ∃ w₀ : {z : V // z ∈ C ∧ 5 < G.edist q z},
      w₀ ∈ ({u, v} : Set {z : V // z ∈ C ∧ 5 < G.edist q z}) ∧
      (grading_earlier G B C q hs L u w₀ ∨ grading_earlier G B C q hs L v w₀) ∧
      gradingRetainedCover G B C q hs L w₀ ⊆
        gradingRetainedCover G B C q hs L u ∩ gradingRetainedCover G B C q hs L v := by
  obtain ⟨huvEarlier, hsub⟩ | ⟨hvuEarlier, hsub⟩ :=
    grading_common_cover_of_adj G B C q hs L W P u v huv
  · refine ⟨v, Set.mem_insert_of_mem u (Set.mem_singleton v), Or.inl huvEarlier, ?_⟩
    exact fun _ hb => ⟨hsub hb, hb⟩
  · refine ⟨u, Set.mem_insert u {v}, Or.inr hvuEarlier, ?_⟩
    exact fun _ hb => ⟨hb, hsub hb⟩

end TPerfect.Internal
