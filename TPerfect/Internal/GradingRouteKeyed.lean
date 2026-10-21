/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRoute
public import TPerfect.KeyDepth
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingListingFacts
import Lean.Elab.Tactic.Omega

/-! Keyed routes in the Routes lemma (the source manuscript).
These ordinary results apply to the actual fixed prefix and witness families. -/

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

/-- Every vertex on the selected keyed prefix has depth at most the key depth. -/
theorem grading_route_keyed_prefix_depth_le (hk : is_keyed G B C q hs z)
    (x : ↥(C ∪ {q}))
    (hx : x.val ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
      (Embedding.induce (C ∪ {q})).toHom).support) :
    internalDepth G C q hs.2.2.2 x ≤ keyDepth G B C q hs L z hk :=
  grading_shortest_prefix_support_depth_le G C q hs.2.2.2
    (keyVertex G B C q hs L z hk) (P.2 z hk).val (P.2 z hk).property.2 x hx

/-- Every listed vertex on the selected keyed prefix has index at most the key index. -/
theorem grading_route_keyed_prefix_index_le (hk : is_keyed G B C q hs z)
    (i : Fin L.length)
    (hi : (L.enumeration i).val.val ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
      (Embedding.induce (C ∪ {q})).toHom).support) :
    i ≤ keyIndex G B C q hs L z hk := by
  classical
  let p := (P.2 z hk).val
  let m := keyVertex G B C q hs L z hk
  have hlen : p.length = internalDepth G C q hs.2.2.2 m := (P.2 z hk).property.2
  rw [Walk.support_map, List.mem_map] at hi
  obtain ⟨v, hv, hvi⟩ := hi
  have heq : v = (L.enumeration i).val := Subtype.ext hvi
  subst v
  obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  change p.getVert j = (L.enumeration i).val at hj
  change j ≤ p.length at hjlen
  have hdepth := grading_shortest_prefix_depth G C q hs.2.2.2 m p hlen j hjlen
  by_cases he : j = p.length
  · have hvm : (L.enumeration i).val = m := by
      rw [← hj, he, Walk.getVert_length]
    have hieq : i = keyIndex G B C q hs L z hk := by
      apply L.enumeration.injective
      apply Subtype.ext
      exact hvm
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

/-- The selected keyed prefix consists of listed vertices with the source bounds. -/
theorem grading_route_keyed_prefix_listed (hk : is_keyed G B C q hs z)
    (x : V)
    (hx : x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
      (Embedding.induce (C ∪ {q})).toHom).support) :
    ∃ i : Fin L.length, (L.enumeration i).val.val = x ∧
      i ≤ keyIndex G B C q hs L z hk ∧
      internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤
        keyDepth G B C q hs L z hk := by
  classical
  have hx' := hx
  rw [Walk.support_map, List.mem_map] at hx'
  obtain ⟨v, hv, hvx⟩ := hx'
  have hd := grading_route_keyed_prefix_depth_le G B C q hs L P z hk v
    (by rw [Walk.support_map, List.mem_map]; exact ⟨v, hv, rfl⟩)
  have hmax : internalDepth G C q hs.2.2.2 v < maxInternalDepth G C q hs.2.2.2 :=
    lt_of_le_of_lt hd (L.enumeration (keyIndex G B C q hs L z hk)).property
  let i := L.enumeration.symm ⟨v, hmax⟩
  have hiv : (L.enumeration i).val = v :=
    congrArg Subtype.val (L.enumeration.apply_symm_apply ⟨v, hmax⟩)
  have hix : (L.enumeration i).val.val = x := by rw [hiv]; exact hvx
  have hisupport := hix.symm ▸ hx
  exact ⟨i, hix, grading_route_keyed_prefix_index_le G B C q hs L P z hk i
    hisupport, grading_route_keyed_prefix_depth_le G B C q hs L P z hk
      (L.enumeration i).val hisupport⟩

/-- The fixed witness is adjacent to a prefix vertex precisely when it is the key. -/
theorem grading_route_keyed_witness_neighbor_iff (hk : is_keyed G B C q hs z)
    (x : V)
    (hx : x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
      (Embedding.induce (C ∪ {q})).toHom).support) :
    G.Adj x (keyWitness G B C q hs L W z hk) ↔
      x = (keyVertex G B C q hs L z hk).val := by
  constructor
  · intro hxb
    obtain ⟨i, hix, hi, _⟩ := grading_route_keyed_prefix_listed G B C q hs L P z hk x hx
    obtain he | hlt := eq_or_lt_of_le hi
    · rw [← hix, he]
      rfl
    · exact (key_minimality G B C q hs L z hk i hlt (W z hk).val
        (W z hk).property.1 (W z hk).property.2.1 (hix.symm ▸ hxb)).elim
  · rintro rfl
    exact (W z hk).property.2.2

/-- The keyed vertex has no neighbour anywhere on its selected prefix. -/
theorem grading_route_keyed_no_prefix_neighbor (hk : is_keyed G B C q hs z)
    (x : V)
    (hx : x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
      (Embedding.induce (C ∪ {q})).toHom).support) : ¬ G.Adj x z.val := by
  obtain ⟨i, hix, _, hd⟩ := grading_route_keyed_prefix_listed G B C q hs L P z hk x hx
  intro hxz
  have hdiff := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
    (L.enumeration i).val ⟨z.val, Or.inl z.property.1⟩ (hix.symm ▸ hxz)
  have hkey := key_depth_le G B C q hs L z hk
  have ht := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  change 6 ≤ internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ at ht
  rw [Nat.dist_eq_sub_of_le (by omega)] at hdiff
  omega

include P in
/-- The fixed witness is at ambient distance at least five and key depth is at least four. -/
theorem grading_route_keyed_witness_dist_and_depth_ge (hk : is_keyed G B C q hs z) :
    5 ≤ G.dist q (keyWitness G B C q hs L W z hk) ∧
      4 ≤ keyDepth G B C q hs L z hk := by
  have hz := grading_far_ambient_dist_ge_six G C q hs.2.2.2
    ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  change 6 ≤ G.dist q z.val at hz
  have hdiff := (W z hk).property.2.1.diff_dist_adj (u := q)
  have hb : 5 ≤ G.dist q (keyWitness G B C q hs L W z hk) := by
    change 5 ≤ G.dist q (W z hk).val
    omega
  have hle := G.dist_le (((P.2 z hk).val.map
    (Embedding.induce (C ∪ {q})).toHom).concat (W z hk).property.2.2)
  simp only [Walk.length_concat, Walk.length_map, (P.2 z hk).property.2] at hle
  change G.dist q (keyWitness G B C q hs L W z hk) ≤
    keyDepth G B C q hs L z hk + 1 at hle
  exact ⟨hb, by omega⟩

/-- The actual keyed route is a path whose traversed subgraph is ambient induced. -/
theorem grading_route_keyed_isPath_and_isInduced (hk : is_keyed G B C q hs z) :
    (gradingRoute G B C q hs L W P z).IsPath ∧
      (gradingRoute G B C q hs L W P z).toSubgraph.IsInduced := by
  classical
  let p := keyedRoutePrefix G B C q hs L P z hk
  let p' := p.map (Embedding.induce (C ∪ {q})).toHom
  let b := keyWitness G B C q hs L W z hk
  let m := keyVertex G B C q hs L z hk
  have hlen : p.length = internalDepth G C q hs.2.2.2 m := (P.2 z hk).property.2
  have hmb : G.Adj m.val b := (W z hk).property.2.2
  have hbz : G.Adj b z.val := (W z hk).property.2.1
  have hbq : b ≠ q := by
    intro he
    have hd := (grading_route_keyed_witness_dist_and_depth_ge G B C q hs L W P z hk).1
    change 5 ≤ G.dist q b at hd
    rw [he, G.dist_self] at hd
    omega
  have hbC : b ∉ C :=
    fun hbC => Set.disjoint_left.mp hs.2.2.1.1 (W z hk).property.1 hbC
  have hfreshb : b ∉ p'.support := by
    intro hb
    rw [Walk.support_map, List.mem_map] at hb
    obtain ⟨v, _, hvb⟩ := hb
    have hvb' : v.val = b := hvb
    rcases v.property with hvC | hvq
    · exact hbC (hvb' ▸ hvC)
    · exact hbq (hvb'.symm.trans (Set.mem_singleton_iff.mp hvq))
  have hnoChordb : ∀ x ∈ p'.support, G.Adj x b → x = m.val := by
    intro x hx hxb
    exact (grading_route_keyed_witness_neighbor_iff G B C q hs L W P z hk x hx).mp hxb
  obtain ⟨hpathb, hinducedb⟩ := isPath_and_isInduced_concat_of_no_chord p'
    (grading_shortest_prefix_isPath G C q hs.2.2.2 m p hlen)
    (grading_shortest_prefix_isInduced G C q hs.2.2.2 m p hlen)
    hfreshb hmb hnoChordb
  have hfreshz : z.val ∉ p'.support := by
    intro hz
    have hd := grading_route_keyed_prefix_depth_le G B C q hs L P z hk
      ⟨z.val, Or.inl z.property.1⟩ hz
    have hkey := key_depth_le G B C q hs L z hk
    have ht := grading_far_internal_depth_ge_six G C q hs.2.2.2
      ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
    change 6 ≤ internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ at ht
    omega
  have hfreshzb : z.val ∉ (p'.concat hmb).support := by
    simp only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨hfreshz, hbz.ne.symm⟩
  have hnoChordz : ∀ x ∈ (p'.concat hmb).support, G.Adj x z.val → x = b := by
    intro x hx hxz
    simp only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (grading_route_keyed_no_prefix_neighbor G B C q hs L P z hk x hx hxz).elim
    · rfl
  rw [gradingRoute]
  simp only [dif_neg hk]
  exact isPath_and_isInduced_concat_of_no_chord (p'.concat hmb) hpathb hinducedb
    hfreshzb hbz hnoChordz

/-- The support of a keyed route consists of its prefix, witness, and endpoint. -/
theorem grading_route_keyed_support_iff (hk : is_keyed G B C q hs z) (x : V) :
    x ∈ (gradingRoute G B C q hs L W P z).support ↔
      (x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
        (Embedding.induce (C ∪ {q})).toHom).support ∨
        x = keyWitness G B C q hs L W z hk) ∨ x = z.val := by
  classical
  have hnp : ¬ is_plain G B C q hs z := hk
  let p' := (keyedRoutePrefix G B C q hs L P z hk).map
    (Embedding.induce (C ∪ {q})).toHom
  let b := keyWitness G B C q hs L W z hk
  let m := keyVertex G B C q hs L z hk
  have hmb : G.Adj m.val b := (W z hk).property.2.2
  have hbz : G.Adj b z.val := (W z hk).property.2.1
  have hroute : gradingRoute G B C q hs L W P z = (p'.concat hmb).concat hbz := by
    simp [gradingRoute, hnp, p', hmb, hbz, b, m]
    rfl
  rw [hroute]
  have hs1 := Walk.support_concat (p'.concat hmb) hbz
  have hs2 := Walk.support_concat p' hmb
  change x ∈ ((p'.concat hmb).concat hbz).support ↔
    (x ∈ p'.support ∨ x = b) ∨ x = z.val
  calc
    x ∈ ((p'.concat hmb).concat hbz).support ↔
        x ∈ (p'.concat hmb).support ∨ x = z.val := by
      exact (congrArg (List.Mem x) hs1).to_iff.trans (by
        constructor
        · intro h
          rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_singleton.mp h)
        · intro h
          rcases h with h | h
          · exact List.mem_append.mpr (Or.inl h)
          · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr h)))

    _ ↔ (x ∈ p'.support ∨ x = b) ∨ x = z.val := by
      apply or_congr _ Iff.rfl
      exact (congrArg (List.Mem x) hs2).to_iff.trans (by
        constructor
        · intro h
          rcases List.mem_append.mp h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_singleton.mp h)
        · intro h
          rcases h with h | h
          · exact List.mem_append.mpr (Or.inl h)
          · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr h)))

/-- A keyed route agrees with its fixed prefix through the prefix endpoint. -/
theorem grading_route_keyed_getVert_prefix (hk : is_keyed G B C q hs z)
    (i : ℕ) (hi : i ≤ (P.2 z hk).val.length) :
    (gradingRoute G B C q hs L W P z).getVert i = ((P.2 z hk).val.getVert i).val := by
  classical
  let p := (P.2 z hk).val
  let m := keyVertex G B C q hs L z hk
  let b := keyWitness G B C q hs L W z hk
  have hmb : G.Adj m.val b := (W z hk).property.2.2
  have hbz : G.Adj b z.val := (W z hk).property.2.1
  have hroute : gradingRoute G B C q hs L W P z =
      ((p.map (Embedding.induce (C ∪ {q})).toHom).concat hmb).concat hbz := by
    have hnp : ¬ is_plain G B C q hs z := hk
    simp [gradingRoute, hnp, keyedRoutePrefix, p, m, b]
    rfl
  rw [hroute]
  have himap : i ≤ (p.map (Embedding.induce (C ∪ {q})).toHom).length := by
    simpa only [Walk.length_map] using hi
  have hione : i ≤ ((p.map (Embedding.induce (C ∪ {q})).toHom).concat hmb).length := by
    rw [Walk.length_concat]
    omega
  exact (getVert_concat_of_le _ hbz i hione).trans
    ((getVert_concat_of_le _ hmb i himap).trans
      (Walk.getVert_map (Embedding.induce (C ∪ {q})).toHom p i))

end TPerfect.Internal
end
