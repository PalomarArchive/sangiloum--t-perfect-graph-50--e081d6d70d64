/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingRouteToVertex
import TPerfect.Internal.AllowedEdgeCommonCover
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The common retained cover and initial extension fields for Allowed edge,
the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The actual later endpoint supplies the retained cover and all extension
fields that do not depend on the selected paths. -/
theorem allowed_edge_extension_base {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (he : gradingAllowedEdge G B C q hs L W P u v)
    (U : Set V) (hUfar : ∀ z ∈ U, z ∈ C ∧ 5 < G.edist q z)
    (hUconn : (G.induce U).Connected)
    (hUlater : ∀ (z : V) (hz : z ∈ U),
      grading_earlier G B C q hs L u ⟨z, hUfar z hz⟩ ∧
      grading_earlier G B C q hs L v ⟨z, hUfar z hz⟩)
    (hvU : ∃ z ∈ U, G.Adj v.val z) :
    ∃ w₀ : {z : V // z ∈ C ∧ 5 < G.edist q z},
      w₀ ∈ ({u, v} : Set {z : V // z ∈ C ∧ 5 < G.edist q z}) ∧
      let B' := gradingRetainedCover G B C q hs L w₀
      B' ⊆ B ∧
      B' ⊆ gradingRetainedCover G B C q hs L u ∩ gradingRetainedCover G B C q hs L v ∧
      U ⊆ C ∧ v.val ∈ C \ U ∧
      (G.induce (U ∪ {v.val})).Connected ∧ covers G B' U ∧
      (∀ x ∈ U ∪ {v.val}, (6 : ℕ∞) ≤ G.edist q x) ∧ q ∉ B' := by
  classical
  obtain ⟨w₀, hw₀, _, hcommon⟩ :=
    grading_exists_later_common_cover_of_adj G B C q hs L W P u v he.1
  have hr := grading_route_to_vertex G B C q hs L W P w₀
  let Z : Set V := {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
    wF.val = w ∧ grading_earlier G B C q hs L w₀ wF}
  have hUZ : U ⊆ Z := by
    intro x hx
    refine ⟨⟨x, hUfar x hx⟩, rfl, ?_⟩
    have horder := hUlater x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw₀
    rcases hw₀ with rfl | rfl
    · exact horder.1
    · exact horder.2
  have hvnot : v.val ∉ U := by
    intro hv
    have hself := (hUlater v.val hv).2
    have heq : (⟨v.val, hUfar v.val hv⟩ : {z : V // z ∈ C ∧ 5 < G.edist q z}) = v :=
      Subtype.ext rfl
    rw [heq] at hself
    simp only [grading_earlier, Prod.lex_def, lt_self_iff_false, false_or,
      and_false] at hself
  have hsubB : gradingRetainedCover G B C q hs L w₀ ⊆ B := by
    unfold gradingRetainedCover
    split <;> exact fun _ hb => hb.1
  have hcover : covers G (gradingRetainedCover G B C q hs L w₀) U := by
    have hc : covers G (gradingRetainedCover G B C q hs L w₀) Z := hr.1.2
    exact ⟨hc.1.mono_right hUZ, fun x hx => hc.2 x (hUZ hx)⟩
  have hconn : (G.induce (U ∪ {v.val})).Connected := by
    obtain ⟨x, hx, hvx⟩ := hvU
    exact G.connected_induce_union hUconn.preconnected Preconnected.of_subsingleton
      hx (Set.mem_singleton v.val) hvx.symm
  have hfar : ∀ x ∈ U ∪ {v.val}, (6 : ℕ∞) ≤ G.edist q x := by
    intro x hx
    have hx5 : (5 : ℕ∞) < G.edist q x := by
      rcases hx with hx | hx
      · exact (hUfar x hx).2
      · have heq : x = v.val := hx
        exact heq.symm ▸ v.property.2
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top 5)).mpr hx5
  exact ⟨w₀, hw₀, hsubB, hcommon, fun x hx => (hUfar x hx).1,
    ⟨v.property.1, hvnot⟩, hconn, hcover, hfar, hr.2.2.2.2.2⟩

end TPerfect.Internal
