/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingRoutes
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingBlockCore
import Lean.Elab.Tactic.Omega

/-! The keyed–keyed allowed-edge paths, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

variable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hu : is_keyed G B C q hs u) (hv : is_keyed G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v)

include hu hv he

/-- The two actual fixed keyed routes, with the allowed edge appended to the
route to `u`, give induced paths of opposite parity supported on those routes. -/
theorem allowed_edge_keyed_keyed_routes :
    let ru := keyDepth G B C q hs L u hu
    let rv := keyDepth G B C q hs L v hv
    let Sa := gradingRoute G B C q hs L W P v
    let Sb := (gradingRoute G B C q hs L W P u).concat he.1
    Sa.IsPath ∧ Sa.toSubgraph.IsInduced ∧ Sb.IsPath ∧ Sb.toSubgraph.IsInduced ∧
      Sa.length = rv + 2 ∧ Sb.length = ru + 3 ∧ Sa.length % 2 ≠ Sb.length % 2 ∧
      (∀ x ∈ Sa.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) ∧
      (∀ x ∈ Sb.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) := by
  classical
  dsimp only
  have hru := grading_routes G B C q hs L W P u
  have hrv := grading_routes G B C q hs L W P v
  have ht := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨u.val, u.property.1, not_le.mpr u.property.2⟩
  change 6 ≤ internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩ at ht
  have hkey := key_depth_le G B C q hs L u hu
  have hdiff := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
    ⟨u.val, Or.inl u.property.1⟩ ⟨v.val, Or.inl v.property.1⟩ he.1
  have htri := Nat.dist_tri_right
    (internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩)
    (internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩)
  have htri' := Nat.dist_tri_left'
    (internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩)
    (internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩)
  have hgap : keyDepth G B C q hs L u hu + 2 ≤
      internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩ := by omega
  have hnoprefix : ∀ x ∈ ((keyedRoutePrefix G B C q hs L P u hu).map
      (Embedding.induce (C ∪ {q})).toHom).support, ¬ G.Adj x v.val := by
    intro x hx hxv
    obtain ⟨i, hi, _, hd⟩ := (hru.2.2.2 hu).1 x hx
    have hdx := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
      (L.enumeration i).val ⟨v.val, Or.inl v.property.1⟩ (hi.symm ▸ hxv)
    rw [Nat.dist_eq_sub_of_le (by omega)] at hdx
    omega
  have hnovb : ¬ G.Adj v.val (keyWitness G B C q hs L W u hu) :=
    (exists_even_walk_le_two_and_not_adj_of_common_parent hs.1 he.1
      (W u hu).property.2.1.symm).2
  have hfresh : v.val ∉ (gradingRoute G B C q hs L W P u).support := by
    intro hx
    rw [gradingRoute] at hx
    simp only [dif_neg hu, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hxb) | hxu
    · obtain ⟨i, hi, _, hd⟩ := (hru.2.2.2 hu).1 v.val hx
      have hiv : (L.enumeration i).val =
          (⟨v.val, Or.inl v.property.1⟩ : ↥(C ∪ {q})) := Subtype.ext hi
      rw [hiv] at hd
      omega
    · exact Set.disjoint_left.mp hs.2.2.1.1 (hxb.symm ▸ (W u hu).property.1)
        v.property.1
    · exact he.1.ne hxu.symm
  have hno : ∀ x ∈ (gradingRoute G B C q hs L W P u).support,
      G.Adj x v.val → x = u.val := by
    intro x hx hxv
    rw [gradingRoute] at hx
    simp only [dif_neg hu, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hxb) | hxu
    · exact (hnoprefix x hx hxv).elim
    · change x = keyWitness G B C q hs L W u hu at hxb
      exact (hnovb (hxb ▸ hxv.symm)).elim
    · exact hxu
  obtain ⟨hpath, hind⟩ := isPath_and_isInduced_concat_of_no_chord
    (gradingRoute G B C q hs L W P u) hru.1 hru.2.1 hfresh he.1 hno
  have hla := grading_route_length_keyed G B C q hs L W P v hv
  have hlb : ((gradingRoute G B C q hs L W P u).concat he.1).length =
      keyDepth G B C q hs L u hu + 3 := by
    rw [Walk.length_concat, grading_route_length_keyed G B C q hs L W P u hu]
  have hpar := congrArg Fin.val he.2
  rw [grading_route_parity_keyed G B C q hs L W P u hu,
    grading_route_parity_keyed G B C q hs L W P v hv] at hpar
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
