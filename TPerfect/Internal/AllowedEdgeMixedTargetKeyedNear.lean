/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingRoutes
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingRouteConcat
import Lean.Elab.Tactic.Omega

/-! The near mixed allowed-edge case with keyed target, the source manuscript. The numerical branch is supplied by mixed classification. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- In the near branch, the fixed keyed route and the fixed plain route followed
by the allowed edge are induced paths of lengths t and t+1. -/
theorem allowed_edge_mixed_target_keyed_near_routes {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hu : is_plain G B C q hs u) (hv : is_keyed G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v)
    (hnear : keyDepth G B C q hs L v hv + 2 =
      internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩) :
    let t := internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩
    let Sa := gradingRoute G B C q hs L W P v
    let Sb := (gradingRoute G B C q hs L W P u).concat he.1
    Sa.IsPath ∧ Sa.toSubgraph.IsInduced ∧ Sb.IsPath ∧ Sb.toSubgraph.IsInduced ∧
      Sa.length = t ∧ Sb.length = t + 1 ∧ Sa.length % 2 ≠ Sb.length % 2 ∧
      (∀ x ∈ Sa.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) ∧
      (∀ x ∈ Sb.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) := by
  classical
  dsimp only
  have hru := grading_routes G B C q hs L W P u
  have hrv := grading_routes G B C q hs L W P v
  have hkey := key_depth_le G B C q hs L v hv
  have hfar := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨v.val, v.property.1, not_le.mpr v.property.2⟩
  change 6 ≤ internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩ at hfar
  have hadj := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
    ⟨u.val, Or.inl u.property.1⟩ ⟨v.val, Or.inl v.property.1⟩ he.1
  have htri := Nat.dist_tri_right
    (internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩)
    (internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩)
  have htri' := Nat.dist_tri_left'
    (internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩)
    (internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩)
  have hdepth : internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩ =
      internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩ + 1 := by omega
  have hfresh : v.val ∉ (gradingRoute G B C q hs L W P u).support := by
    intro hx
    obtain ⟨i, hi, _, hd⟩ := (hru.2.2.1 hu).1 v.val hx he.1.ne.symm
    have hiv : (L.enumeration i).val =
        (⟨v.val, Or.inl v.property.1⟩ : ↥(C ∪ {q})) := Subtype.ext hi
    rw [hiv, hdepth] at hd
    omega
  have hno : ∀ x ∈ (gradingRoute G B C q hs L W P u).support,
      G.Adj x v.val → x = u.val := by
    intro x hx hxv
    by_cases hxu : x = u.val
    · exact hxu
    · obtain ⟨i, hi, _, hd⟩ := (hru.2.2.1 hu).1 x hx hxu
      have hdx := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
        (L.enumeration i).val ⟨v.val, Or.inl v.property.1⟩ (hi.symm ▸ hxv)
      rw [Nat.dist_eq_sub_of_le (by omega)] at hdx
      omega
  obtain ⟨hpath, hind⟩ := isPath_and_isInduced_concat_of_no_chord
    (gradingRoute G B C q hs L W P u) hru.1 hru.2.1 hfresh he.1 hno
  have hla : (gradingRoute G B C q hs L W P v).length =
      internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩ := by
    rw [grading_route_length_keyed G B C q hs L W P v hv, hnear]
  have hlb : ((gradingRoute G B C q hs L W P u).concat he.1).length =
      internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩ + 1 := by
    rw [Walk.length_concat, grading_route_length_plain G B C q hs L W P u hu]
  refine ⟨hrv.1, hrv.2.1, hpath, hind, hla, hlb, ?_, ?_, ?_⟩
  · rw [hla, hlb]
    omega
  · exact fun _ hx => Or.inr hx
  · intro x hx
    simp only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr (Walk.end_mem_support _)

end TPerfect.Internal
