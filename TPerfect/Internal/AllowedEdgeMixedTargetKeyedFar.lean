/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingRoutes
public import TPerfect.GradingLater
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingRoutePlain
import TPerfect.Internal.GradingBlockCore
import Mathlib.Combinatorics.SimpleGraph.Walks.Subwalks
import Lean.Elab.Tactic.Omega

/-! The far mixed allowed-edge case ending at the keyed vertex,
the source manuscript. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal
open SimpleGraph

/-- In the far branch the second path uses the actual plain prefix truncated at
depth t−2 when that vertex meets the keyed target, and the full route otherwise.
The later set supplies the essential exclusion of equality with the plain parent. -/
theorem allowed_edge_mixed_target_keyed_far_routes {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hu : is_plain G B C q hs u) (hv : is_keyed G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v)
    (hfar : keyDepth G B C q hs L v hv + 4 ≤
      internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩)
    (U : Set V) (hUfar : ∀ z ∈ U, z ∈ C ∧ 5 < G.edist q z)
    (hUlater : ∀ (z : V) (hz : z ∈ U),
      grading_earlier G B C q hs L u ⟨z, hUfar z hz⟩ ∧
      grading_earlier G B C q hs L v ⟨z, hUfar z hz⟩)
    (hvU : ∃ z ∈ U, G.Adj v.val z) :
    let t := internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩
    let p := (P.1 u hu).val
    let z := p.getVert (t - 2)
    let Sa := gradingRoute G B C q hs L W P v
    ∃ Sb : G.Walk q v.val,
      ((∃ h : G.Adj z.val v.val,
          Sb = ((p.take (t - 2)).map (Embedding.induce (C ∪ {q})).toHom).concat h) ∨
        (¬ G.Adj z.val v.val ∧ Sb = (gradingRoute G B C q hs L W P u).concat he.1)) ∧
      Sa.IsPath ∧ Sa.toSubgraph.IsInduced ∧ Sb.IsPath ∧ Sb.toSubgraph.IsInduced ∧
      Sa.length = keyDepth G B C q hs L v hv + 2 ∧
      (Sb.length = t - 1 ∨ Sb.length = t + 1) ∧ Sa.length % 2 ≠ Sb.length % 2 ∧
      (∀ x ∈ Sa.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) ∧
      (∀ x ∈ Sb.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) := by
  classical
  let t := internalDepth G C q hs.2.2.2 ⟨u.val, Or.inl u.property.1⟩
  let s := internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩
  let p := (P.1 u hu).val
  let m := parentVertex G B C q hs L u hu
  let k := t - 2
  let z := p.getVert k
  have ht : 4 ≤ t := by change _ + 4 ≤ t at hfar; omega
  obtain ⟨hmu, hmdepth, _⟩ :=
    grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L u hu
  have hplen : p.length = internalDepth G C q hs.2.2.2 m := (P.1 u hu).property.2
  have hpt : p.length = t - 1 := hplen.trans hmdepth
  have hk : k ≤ p.length := by dsimp only [k]; omega
  have hdiff := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
    ⟨u.val, Or.inl u.property.1⟩ ⟨v.val, Or.inl v.property.1⟩ he.1
  have htri := Nat.dist_tri_left' t s
  have hslow : t - 1 ≤ s := by change Nat.dist t s ≤ 1 at hdiff; omega
  have hvm : v.val ≠ m.val := by
    intro heq
    obtain ⟨w, hw, hvw⟩ := hvU
    have hn := ((grading_later_vertices G B C q hs L u).1 hu
      ⟨w, hUfar w hw⟩ (hUlater w hw).1).2.1
      (parentIndex G B C q hs L u hu) le_rfl
    exact hn (heq ▸ hvw)
  have hnm : ¬ G.Adj m.val v.val := by
    intro hmv
    exact (exists_even_walk_le_two_and_not_adj_of_common_parent hs.1 hmu hmv).2 he.1
  have hlow : ∀ a : ↥(C ∪ {q}), G.Adj a.val v.val →
      t - 2 ≤ internalDepth G C q hs.2.2.2 a := by
    intro a hav
    have hd := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
      a ⟨v.val, Or.inl v.property.1⟩ hav
    have htr := Nat.dist_tri_right (internalDepth G C q hs.2.2.2 a) s
    change Nat.dist (internalDepth G C q hs.2.2.2 a) s ≤ 1 at hd
    omega
  have hru := grading_routes G B C q hs L W P u
  have hrv := grading_routes G B C q hs L W P v
  have hla := grading_route_length_keyed G B C q hs L W P v hv
  have hpar := congrArg Fin.val he.2
  rw [grading_route_parity_plain G B C q hs L W P u hu,
    grading_route_parity_keyed G B C q hs L W P v hv] at hpar
  change t % 2 = _ at hpar
  have hsupport : ∀ a ∈ p.support,
      a.val ∈ (gradingRoute G B C q hs L W P u).support := by
    intro a ha
    apply (grading_route_plain_support_iff G B C q hs L W P u hu a.val).mpr
    left
    change a.val ∈ ((P.1 u hu).val.map (Embedding.induce (C ∪ {q})).toHom).support
    rw [Walk.support_map, List.mem_map]
    exact ⟨a, ha, rfl⟩
  by_cases hzy : G.Adj z.val v.val
  · let p0 := p.take k
    let p0' := p0.map (Embedding.induce (C ∪ {q})).toHom
    have hp0len : p0.length = k := by
      exact (Walk.take_length p k).trans (Nat.min_eq_left hk)
    have hp0short : p0.length = internalDepth G C q hs.2.2.2 z :=
      length_eq_dist_of_subwalk hplen (p.isSubwalk_take k)
    have hfresh : v.val ∉ p0'.support := by
      intro hvp
      have hd := grading_shortest_prefix_support_depth_le G C q hs.2.2.2 z p0 hp0short
        ⟨v.val, Or.inl v.property.1⟩ hvp
      change s ≤ _ at hd
      rw [← hp0short, hp0len] at hd
      dsimp only [k] at hd
      omega
    have hno : ∀ x ∈ p0'.support, G.Adj x v.val → x = z.val := by
      intro x hx hxv
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp ha
      have hjdepth := grading_shortest_prefix_depth G C q hs.2.2.2 z p0 hp0short j hjle
      rw [hj] at hjdepth
      have hlo := hlow a hxv
      have hjeq : j = p0.length := by dsimp only [k] at hp0len; omega
      have haz : a = z := by rw [← hj, hjeq]; exact Walk.getVert_length p0
      exact congrArg Subtype.val haz
    obtain ⟨hpath, hind⟩ := isPath_and_isInduced_concat_of_no_chord p0'
      (grading_shortest_prefix_isPath G C q hs.2.2.2 z p0 hp0short)
      (grading_shortest_prefix_isInduced G C q hs.2.2.2 z p0 hp0short)
      hfresh hzy hno
    have hlb : (p0'.concat hzy).length = t - 1 := by
      simp only [Walk.length_concat, Walk.length_map, hp0len, p0']
      dsimp only [k]
      omega
    refine ⟨p0'.concat hzy, Or.inl ⟨hzy, rfl⟩,
      hrv.1, hrv.2.1, hpath, hind, hla, Or.inl hlb, ?_, ?_, ?_⟩
    · intro heq
      have heq' : (gradingRoute G B C q hs L W P v).length % 2 = (t - 1) % 2 :=
        heq.trans (congrArg (· % 2) hlb)
      rw [hla] at heq'
      omega
    · exact fun _ hx => Or.inr hx
    · intro x hx
      have hsupp : (p0'.concat hzy).support = p0'.support ++ [v.val] :=
        Walk.support_concat p0' hzy
      have hx' : x ∈ p0'.support ∨ x = v.val := by
        rcases List.mem_append.mp ((congrArg (List.Mem x) hsupp).mp hx) with
          h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_singleton.mp h)
      rcases hx' with hx | rfl
      · rw [Walk.support_map, List.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Or.inl (hsupport a ((p.isSubwalk_take k).support_subset ha))
      · exact Or.inr (Walk.end_mem_support _)
  · have hfresh : v.val ∉ (gradingRoute G B C q hs L W P u).support := by
      intro hx
      rcases (grading_route_plain_support_iff G B C q hs L W P u hu v.val).mp hx with
        hx | hxu
      · rw [Walk.support_map, List.mem_map] at hx
        obtain ⟨a, ha, hav⟩ := hx
        have hae : a = (⟨v.val, Or.inl v.property.1⟩ : ↥(C ∪ {q})) := Subtype.ext hav
        obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp ha
        have hjdepth := grading_shortest_prefix_depth G C q hs.2.2.2 m p hplen j hjle
        rw [hj, hae] at hjdepth
        change s = j at hjdepth
        change j ≤ p.length at hjle
        have hjeq : j = p.length := by omega
        have ham : a = m := by rw [← hj, hjeq]; exact Walk.getVert_length p
        exact hvm ((congrArg Subtype.val hae).symm.trans (congrArg Subtype.val ham))
      · exact he.1.ne hxu.symm
    have hno : ∀ x ∈ (gradingRoute G B C q hs L W P u).support,
        G.Adj x v.val → x = u.val := by
      intro x hx hxv
      rcases (grading_route_plain_support_iff G B C q hs L W P u hu x).mp hx with
        hx | hxu
      · rw [Walk.support_map, List.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp ha
        have hjdepth := grading_shortest_prefix_depth G C q hs.2.2.2 m p hplen j hjle
        rw [hj] at hjdepth
        have hlo := hlow a hxv
        change j ≤ p.length at hjle
        have hjcases : j = k ∨ j = p.length := by dsimp only [k]; omega
        rcases hjcases with hjk | hjend
        · have haz : a = z := by rw [← hj, hjk]
          exact (hzy (haz ▸ hxv)).elim
        · have ham : a = m := by rw [← hj, hjend]; exact Walk.getVert_length p
          exact (hnm (ham ▸ hxv)).elim
      · exact hxu
    obtain ⟨hpath, hind⟩ := isPath_and_isInduced_concat_of_no_chord
      (gradingRoute G B C q hs L W P u) hru.1 hru.2.1 hfresh he.1 hno
    have hlb : ((gradingRoute G B C q hs L W P u).concat he.1).length = t + 1 := by
      rw [Walk.length_concat, grading_route_length_plain G B C q hs L W P u hu]
    refine ⟨(gradingRoute G B C q hs L W P u).concat he.1, Or.inr ⟨hzy, rfl⟩,
      hrv.1, hrv.2.1, hpath, hind, hla, Or.inr hlb, ?_, ?_, ?_⟩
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
