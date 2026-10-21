/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingRoutes
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingRoutePlain
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingBlockCore
import Lean.Elab.Tactic.Omega

/-! The plain–plain allowed-edge paths, the source manuscript. -/

set_option backward.isDefEq.respectTransparency.types false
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
    (hu : is_plain G B C q hs u) (hv : is_plain G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v)

include hu hv he

/-- An allowed edge with two plain ends joins equal internal depths. -/
theorem allowed_edge_plain_plain_depth_eq :
    internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩ =
      internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩ := by
  have hp := congrArg Fin.val he.2
  rw [grading_route_parity_plain G B C q hs L W P u hu,
    grading_route_parity_plain G B C q hs L W P v hv] at hp
  have hd := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
    ⟨u.val, Or.inl u.property.1⟩ ⟨v.val, Or.inl v.property.1⟩ he.1
  have hab := Nat.dist_tri_right
    (internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩)
    (internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩)
  have hba := Nat.dist_tri_left'
    (internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩)
    (internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩)
  omega

/-- The fixed route to `v` and the fixed route to `u` followed by the allowed edge
are induced paths of consecutive lengths, supported on the two original routes. -/
theorem allowed_edge_plain_plain_routes :
    let t := internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩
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
  have hdepth := allowed_edge_plain_plain_depth_eq G B C q hs L W P u v hu hv he
  have ht := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨u.val, u.property.1, not_le.mpr u.property.2⟩
  change 6 ≤ internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩ at ht
  rw [hdepth] at ht
  have hru := grading_routes G B C q hs L W P u
  have hrv := grading_routes G B C q hs L W P v
  have hfresh : v.val ∉ (gradingRoute G B C q hs L W P u).support := by
    intro hmem
    obtain ⟨i, hi, _, hd⟩ := (hru.2.2.1 hu).1 v.val hmem he.1.ne.symm
    have hvi : (L.enumeration i).val =
        (⟨v.val, Or.inl v.property.1⟩ : ↥(C ∪ {q})) := Subtype.ext hi
    rw [hvi, hdepth] at hd
    omega
  have hno : ∀ x ∈ (gradingRoute G B C q hs L W P u).support,
      G.Adj x v.val → x = u.val := by
    intro x hx hxv
    by_cases hxu : x = u.val
    · exact hxu
    · have hx := (grading_route_plain_support_iff G B C q hs L W P u hu x).mp hx
      have hprefix := hx.resolve_right hxu
      let e : (G.induce (C ∪ {q})) ↪g G := Embedding.induce (C ∪ {q})
      have hmap : x ∈ (P.1 u hu).val.support.map e.toHom := by
        rw [← Walk.support_map e.toHom (P.1 u hu).val]
        exact hprefix
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      let p := (P.1 u hu).val
      let m := parentVertex G B C q hs L u hu
      have hlen : p.length = internalDepth G C q hs.2.2.2 m := (P.1 u hu).property.2
      obtain ⟨hmu, hmdepth, _⟩ :=
        grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L u hu
      by_cases hjend : j = p.length
      · have hym : y = m := by
          rw [← hj, hjend]
          exact Walk.getVert_length p
        have hmv : G.Adj m.val v.val := by
          change G.Adj y.val v.val at hxv
          simpa only [hym] using hxv
        exact ((exists_even_walk_le_two_and_not_adj_of_common_parent hs.1 hmu hmv).2 he.1).elim
      · have hydepth : internalDepth G C q hs.2.2.2 y ≤
            internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩ - 2 := by
          have hjdepth := grading_shortest_prefix_depth G C q hs.2.2.2 m p hlen j hjle
          rw [hj] at hjdepth
          change internalDepth G C q hs.2.2.2 m = _ at hmdepth
          rw [hmdepth, hdepth] at hlen
          change j ≤ p.length at hjle
          omega
        exact (hrv.2.2.1 hv |>.2 y hydepth hxv.symm).elim
  obtain ⟨hpath, hind⟩ := isPath_and_isInduced_concat_of_no_chord
    (gradingRoute G B C q hs L W P u) hru.1 hru.2.1 hfresh he.1 hno
  have hla := grading_route_length_plain G B C q hs L W P v hv
  have hlb : ((gradingRoute G B C q hs L W P u).concat he.1).length =
      internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩ + 1 := by
    rw [Walk.length_concat, grading_route_length_plain G B C q hs L W P u hu, hdepth]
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
