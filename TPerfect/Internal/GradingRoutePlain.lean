/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRoute
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingListingFacts
import Lean.Elab.Tactic.Omega

/-! Plain routes in the Routes lemma (the source manuscript).
Every result uses the actual route with the fixed supplied prefix family. -/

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
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})

/-- The actual plain route is a path whose traversed subgraph is ambient induced. -/
theorem grading_route_plain_isPath_and_isInduced (hp : is_plain G B C q hs z) :
    (gradingRoute G B C q hs L W P z).IsPath ∧
      (gradingRoute G B C q hs L W P z).toSubgraph.IsInduced := by
  classical
  let p := (P.1 z hp).val
  let m := parentVertex G B C q hs L z hp
  let t := internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩
  have hlen : p.length = internalDepth G C q hs.2.2.2 m := (P.1 z hp).property.2
  obtain ⟨hadj, hm, hno⟩ :=
    grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hp
  change internalDepth G C q hs.2.2.2 m = t - 1 at hm
  have ht : 6 ≤ t := by
    obtain ⟨r, hr⟩ := (hs.2.2.2 ⟨q, Or.inr (Set.mem_singleton q)⟩
      ⟨z.val, Or.inl z.property.1⟩).exists_walk_length_eq_dist
    have hle := G.edist_le (r.map (Embedding.induce (C ∪ {q})).toHom)
    have hrt : r.length = t := hr
    simp only [Walk.length_map, hrt] at hle
    have hcast : (5 : ℕ∞) < (t : ℕ∞) := lt_of_lt_of_le z.property.2 hle
    exact_mod_cast hcast
  have hfresh : z.val ∉ (p.map (Embedding.induce (C ∪ {q})).toHom).support := by
    intro hz
    have hd := grading_shortest_prefix_support_depth_le G C q hs.2.2.2 m p hlen
      ⟨z.val, Or.inl z.property.1⟩ hz
    change t ≤ internalDepth G C q hs.2.2.2 m at hd
    omega
  have hnoChord : ∀ x ∈ (p.map (Embedding.induce (C ∪ {q})).toHom).support,
      G.Adj x z.val → x = m.val := by
    intro x hx hxz
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨i, hi, hilen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hdepth := grading_shortest_prefix_depth G C q hs.2.2.2 m p hlen i hilen
    by_cases he : i = p.length
    · rw [← hi, he, Walk.getVert_length]
      rfl
    · have hvdepth : internalDepth G C q hs.2.2.2 v ≤ t - 2 := by
        rw [← hi, hdepth]
        omega
      exact (hno v hvdepth hxz).elim
  rw [gradingRoute]
  simp only [dif_pos hp]
  exact isPath_and_isInduced_concat_of_no_chord
    (p.map (Embedding.induce (C ∪ {q})).toHom)
    (grading_shortest_prefix_isPath G C q hs.2.2.2 m p hlen)
    (grading_shortest_prefix_isInduced G C q hs.2.2.2 m p hlen)
    hfresh hadj hnoChord

/-- Every route vertex except its final plain vertex has internal depth at most `t-1`. -/
theorem grading_route_plain_support_depth_le (hp : is_plain G B C q hs z)
    (x : ↥(C ∪ {q})) (hx : x.val ∈ (gradingRoute G B C q hs L W P z).support)
    (hxz : x.val ≠ z.val) :
    internalDepth G C q hs.2.2.2 x ≤
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 1 := by
  classical
  simp [gradingRoute, hp, Walk.support_concat] at hx
  have hxprefix := hx.resolve_right hxz
  have hd := grading_shortest_prefix_support_depth_le G C q hs.2.2.2
    (parentVertex G B C q hs L z hp) (P.1 z hp).val (P.1 z hp).property.2 x hxprefix
  rw [(grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hp).2.1] at hd
  exact hd

/-- Every listed route vertex except its final plain vertex has index at most the parent. -/
theorem grading_route_plain_support_index_le (hp : is_plain G B C q hs z)
    (i : Fin L.length)
    (hi : (L.enumeration i).val.val ∈ (gradingRoute G B C q hs L W P z).support)
    (hiz : (L.enumeration i).val.val ≠ z.val) :
    i ≤ parentIndex G B C q hs L z hp := by
  classical
  let p := (P.1 z hp).val
  let m := parentVertex G B C q hs L z hp
  have hlen : p.length = internalDepth G C q hs.2.2.2 m := (P.1 z hp).property.2
  simp [gradingRoute, hp, Walk.support_concat] at hi
  have hiprefix := hi.resolve_right hiz
  let e : (G.induce (C ∪ {q})) ↪g G := Embedding.induce (C ∪ {q})
  have hiprefix' : (L.enumeration i).val.val ∈ p.support.map e.toHom := by
    rw [← Walk.support_map e.toHom p]
    exact hiprefix
  obtain ⟨v, hv, hvi⟩ := List.mem_map.mp hiprefix'
  have heq : v = (L.enumeration i).val := Subtype.ext hvi
  subst v
  obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hdepth := grading_shortest_prefix_depth G C q hs.2.2.2 m p hlen j hjlen
  by_cases he : j = p.length
  · have hvparent : (L.enumeration i).val = m := by
      rw [← hj, he, Walk.getVert_length]
    have hieq : i = parentIndex G B C q hs L z hp := by
      apply L.enumeration.injective
      apply Subtype.ext
      exact hvparent
    exact hieq.le
  · apply le_of_lt
    apply GradingListing.index_lt_of_depth_lt G C q hs.2.2.2 L
    change internalDepth G C q hs.2.2.2 (L.enumeration i).val <
      internalDepth G C q hs.2.2.2 m
    calc
      internalDepth G C q hs.2.2.2 (L.enumeration i).val = j := by
        rw [← hj]
        exact hdepth
      _ < p.length := lt_of_le_of_ne hjlen he
      _ = internalDepth G C q hs.2.2.2 m := hlen

/-- Every route vertex except its final plain vertex belongs to the listing,
with the claimed depth and index bounds. -/
theorem grading_route_plain_support_listed (hp : is_plain G B C q hs z)
    (x : V) (hx : x ∈ (gradingRoute G B C q hs L W P z).support) (hxz : x ≠ z.val) :
    ∃ i : Fin L.length, (L.enumeration i).val.val = x ∧
      i ≤ parentIndex G B C q hs L z hp ∧
      internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤
        internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 1 := by
  classical
  have hxprefix : x ∈ ((P.1 z hp).val.map (Embedding.induce (C ∪ {q})).toHom).support := by
    simp [gradingRoute, hp, Walk.support_concat] at hx
    exact hx.resolve_right hxz
  rw [Walk.support_map, List.mem_map] at hxprefix
  obtain ⟨v, hv, hvx⟩ := hxprefix
  have hvx' : v.val = x := hvx
  have hvbound := grading_shortest_prefix_support_depth_le G C q hs.2.2.2
    (parentVertex G B C q hs L z hp) (P.1 z hp).val (P.1 z hp).property.2 v
    (by rw [Walk.support_map, List.mem_map]; exact ⟨v, hv, rfl⟩)
  have hvmax : internalDepth G C q hs.2.2.2 v < maxInternalDepth G C q hs.2.2.2 :=
    lt_of_le_of_lt hvbound (L.enumeration (parentIndex G B C q hs L z hp)).property
  let i := L.enumeration.symm ⟨v, hvmax⟩
  have hiv : (L.enumeration i).val = v :=
    congrArg Subtype.val (L.enumeration.apply_symm_apply ⟨v, hvmax⟩)
  have hix : (L.enumeration i).val.val = x := by rw [hiv]; exact hvx'
  have hisupport : (L.enumeration i).val.val ∈ (gradingRoute G B C q hs L W P z).support :=
    hix.symm ▸ hx
  have hine : (L.enumeration i).val.val ≠ z.val := hix.symm ▸ hxz
  exact ⟨i, hix, grading_route_plain_support_index_le G B C q hs L W P z hp i
    hisupport hine, grading_route_plain_support_depth_le G B C q hs L W P z hp
    (L.enumeration i).val hisupport hine⟩

include L in
/-- The final plain vertex has no neighbour at internal depth at most `t-2`. -/
theorem grading_route_plain_no_neighbor_of_depth_le (hp : is_plain G B C q hs z)
    (x : ↥(C ∪ {q}))
    (hx : internalDepth G C q hs.2.2.2 x ≤
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 2) :
    ¬ G.Adj x.val z.val :=
  (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hp).2.2 x hx

/-- The support of a plain route is its prefix and final vertex. -/
theorem grading_route_plain_support_iff (hp : is_plain G B C q hs z) (x : V) :
    x ∈ (gradingRoute G B C q hs L W P z).support ↔
      x ∈ ((P.1 z hp).val.map (Embedding.induce (C ∪ {q})).toHom).support ∨
        x = z.val := by
  classical
  let p' := (P.1 z hp).val.map (Embedding.induce (C ∪ {q})).toHom
  have hpar : G.Adj (parentVertex G B C q hs L z hp).val z.val := by
    obtain ⟨i, hi, he⟩ := (parent_vertex_characterization G B C q hs L z hp _).mp rfl
    exact he ▸ hi.1
  have hroute : gradingRoute G B C q hs L W P z = p'.concat hpar := by
    simp [gradingRoute, hp, p', hpar]
  rw [hroute]
  have hsupp := Walk.support_concat p' hpar
  change x ∈ (p'.concat hpar).support ↔ x ∈ p'.support ∨ x = z.val
  exact (congrArg (List.Mem x) hsupp).to_iff.trans (by
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
    · intro h
      rcases h with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr h)))

/-- A plain route agrees with its fixed prefix up to the prefix endpoint. -/
theorem grading_route_plain_getVert_prefix (hp : is_plain G B C q hs z)
    (i : ℕ) (hi : i ≤ (P.1 z hp).val.length) :
    (gradingRoute G B C q hs L W P z).getVert i = ((P.1 z hp).val.getVert i).val := by
  classical
  let p := (P.1 z hp).val
  have he : G.Adj (parentVertex G B C q hs L z hp).val z.val :=
    (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hp).1
  have hroute : gradingRoute G B C q hs L W P z =
      (p.map (Embedding.induce (C ∪ {q})).toHom).concat he := by
    simp [gradingRoute, hp, p]
  rw [hroute]
  have himap : i ≤ (p.map (Embedding.induce (C ∪ {q})).toHom).length := by
    simpa only [Walk.length_map] using hi
  exact (getVert_concat_of_le _ he i himap).trans
    (Walk.getVert_map (Embedding.induce (C ∪ {q})).toHom p i)

end TPerfect.Internal
