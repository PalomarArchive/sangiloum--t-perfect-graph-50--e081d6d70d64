/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingEarlier
import TPerfect.Internal.AllowedEdgePlainPlain
import TPerfect.Internal.AllowedEdgeKeyedKeyed
import TPerfect.Internal.AllowedEdgeMixedTargetPlain
import TPerfect.Internal.AllowedEdgeMixedTargetKeyedNear
import TPerfect.Internal.AllowedEdgeMixedTargetKeyedFar
import TPerfect.Internal.MixedPlainKeyedClassification

/-! Assembly of all Allowed edge route cases, the source manuscript.
The route to the target remains fixed, including in the truncated mixed case. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The fixed route to the target has an induced companion of opposite parity,
with both supports contained in the two original fixed routes. -/
theorem allowed_edge_route_pair {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (he : gradingAllowedEdge G B C q hs L W P u v)
    (U : Set V) (hUfar : ∀ z ∈ U, z ∈ C ∧ 5 < G.edist q z)
    (hUlater : ∀ (z : V) (hz : z ∈ U),
      grading_earlier G B C q hs L u ⟨z, hUfar z hz⟩ ∧
      grading_earlier G B C q hs L v ⟨z, hUfar z hz⟩)
    (hvU : ∃ z ∈ U, G.Adj v.val z) :
    let Sa := gradingRoute G B C q hs L W P v
    ∃ Sb : G.Walk q v.val,
      Sa.IsPath ∧ Sa.toSubgraph.IsInduced ∧ Sb.IsPath ∧ Sb.toSubgraph.IsInduced ∧
      Sa.length % 2 ≠ Sb.length % 2 ∧
      (∀ x ∈ Sa.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) ∧
      (∀ x ∈ Sb.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) := by
  classical
  dsimp only
  by_cases hu : is_plain G B C q hs u
  · by_cases hv : is_plain G B C q hs v
    · obtain ⟨hsa, hisa, hsb, hisb, _, _, hpar, hsuba, hsubb⟩ :=
        allowed_edge_plain_plain_routes G B C q hs L W P u v hu hv he
      exact ⟨(gradingRoute G B C q hs L W P u).concat he.1,
        hsa, hisa, hsb, hisb, hpar, hsuba, hsubb⟩
    · have hvk : is_keyed G B C q hs v := hv
      obtain ⟨_, _, hnear | hfar⟩ := mixed_plain_keyed_classification
        G B C q hs L W P u v hu hvk he.1 he.2
      · obtain ⟨hsa, hisa, hsb, hisb, _, _, hpar, hsuba, hsubb⟩ :=
          allowed_edge_mixed_target_keyed_near_routes G B C q hs L W P u v hu hvk he hnear
        exact ⟨(gradingRoute G B C q hs L W P u).concat he.1,
          hsa, hisa, hsb, hisb, hpar, hsuba, hsubb⟩
      · obtain ⟨Sb, _, hsa, hisa, hsb, hisb, _, _, hpar, hsuba, hsubb⟩ :=
          allowed_edge_mixed_target_keyed_far_routes G B C q hs L W P u v hu hvk he
            hfar U hUfar hUlater hvU
        exact ⟨Sb, hsa, hisa, hsb, hisb, hpar, hsuba, hsubb⟩
  · have huk : is_keyed G B C q hs u := hu
    by_cases hv : is_plain G B C q hs v
    · obtain ⟨hsa, hisa, hsb, hisb, _, _, hpar, hsuba, hsubb⟩ :=
        allowed_edge_mixed_target_plain_routes G B C q hs L W P u v huk hv he
      exact ⟨(gradingRoute G B C q hs L W P u).concat he.1,
        hsa, hisa, hsb, hisb, hpar, hsuba, hsubb⟩
    · have hvk : is_keyed G B C q hs v := hv
      obtain ⟨hsa, hisa, hsb, hisb, _, _, hpar, hsuba, hsubb⟩ :=
        allowed_edge_keyed_keyed_routes G B C q hs L W P u v huk hvk he
      exact ⟨(gradingRoute G B C q hs L W P u).concat he.1,
        hsa, hisa, hsb, hisb, hpar, hsuba, hsubb⟩

end TPerfect.Internal
