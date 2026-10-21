/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.GradingAllowedEdge
import TPerfect.Internal.AllowedEdgeKeyedKeyed
import TPerfect.Internal.GradingRouteKeyed
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingBlockCore
import TPerfect.Internal.GradingRouteFacts

/-! The keyed–keyed closing paths, the source manuscript. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem closing_keyed_prefix_to_witness {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hv : is_keyed G B C q hs v) :
    let A := ((keyedRoutePrefix G B C q hs L P v hv).map
      (Embedding.induce (C ∪ {q})).toHom).concat (W v hv).property.2.2
    A.IsPath ∧ A.toSubgraph.IsInduced ∧
      A.length = keyDepth G B C q hs L v hv + 1 ∧
      (∀ x ∈ A.support, x ∈ C ∪ {q} ∨ x = keyWitness G B C q hs L W v hv) := by
  dsimp only
  let p := keyedRoutePrefix G B C q hs L P v hv
  let K := p.map (Embedding.induce (C ∪ {q})).toHom
  let b := keyWitness G B C q hs L W v hv
  have hlen : p.length = internalDepth G C q hs.2.2.2
      (keyVertex G B C q hs L v hv) := (P.2 v hv).property.2
  have hsupp : ∀ x ∈ K.support, x ∈ C ∪ {q} := by
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have hbq : b ≠ q := by
    intro h
    have hd := (grading_route_keyed_witness_dist_and_depth_ge G B C q hs L W P v hv).1
    change 5 ≤ G.dist q b at hd
    rw [h, G.dist_self] at hd
    omega
  have hbcq : b ∉ C ∪ {q} := by
    rintro (hc | hq)
    · exact Set.disjoint_left.mp hs.2.2.1.1 (W v hv).property.1 hc
    · exact hbq hq
  have hfresh : b ∉ K.support := fun hx => hbcq (hsupp b hx)
  have hno : ∀ x ∈ K.support, G.Adj x b → x = (keyVertex G B C q hs L v hv).val := by
    intro x hx hxb
    exact (grading_route_keyed_witness_neighbor_iff G B C q hs L W P v hv x hx).mp hxb
  obtain ⟨hpath, hind⟩ := isPath_and_isInduced_concat_of_no_chord K
    (grading_shortest_prefix_isPath G C q hs.2.2.2 _ p hlen)
    (grading_shortest_prefix_isInduced G C q hs.2.2.2 _ p hlen)
    hfresh (W v hv).property.2.2 hno
  refine ⟨hpath, hind, ?_, ?_⟩
  · simp only [Walk.length_concat, Walk.length_map]
    change p.length + 1 = _
    rw [hlen]
    rfl
  · intro x hx
    simp only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    exact hx.elim (fun h => Or.inl (hsupp x h)) Or.inr

private theorem closing_keyed_keyed_ordered {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hu : is_keyed G B C q hs u) (hv : is_keyed G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v)
    (horder : keyIndex G B C q hs L u hu < keyIndex G B C q hs L v hv) :
    ∃ b z : V, b ∈ B ∧ z ∈ B ∧ b ≠ z ∧ G.Adj b v.val ∧ G.Adj z u.val ∧
      ∃ S1 S2 : G.Walk q b,
        S1.IsPath ∧ S1.toSubgraph.IsInduced ∧ S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
        S1.length % 2 ≠ S2.length % 2 ∧
        (∀ x ∈ S1.support, x ∈ C ∪ {q} ∪ {b, z}) ∧
        (∀ x ∈ S2.support, x ∈ C ∪ {q} ∪ {b, z}) := by
  classical
  let b := keyWitness G B C q hs L W v hv
  let z := keyWitness G B C q hs L W u hu
  have hb : b ∈ B := (W v hv).property.1
  have hz : z ∈ B := (W u hu).property.1
  have hbv : G.Adj b v.val := (W v hv).property.2.1
  have hzu : G.Adj z u.val := (W u hu).property.2.1
  have hnobu : ¬ G.Adj b u.val :=
    fun h => (exists_even_walk_le_two_and_not_adj_of_common_parent hs.1
      he.1.symm hbv.symm).2 h.symm
  have hbz : b ≠ z := by
    intro h
    exact hnobu (h ▸ hzu)
  have hbq : b ≠ q := by
    intro h
    have hd := (grading_route_keyed_witness_dist_and_depth_ge G B C q hs L W P v hv).1
    change 5 ≤ G.dist q b at hd
    rw [h, G.dist_self] at hd
    omega
  have hbcq : b ∉ C ∪ {q} := by
    rintro (hc | hq)
    · exact Set.disjoint_left.mp hs.2.2.1.1 hb hc
    · exact hbq hq
  let Ku := (keyedRoutePrefix G B C q hs L P u hu).map
    (Embedding.induce (C ∪ {q})).toHom
  let Au := Ku.concat (W u hu).property.2.2
  let Av := ((keyedRoutePrefix G B C q hs L P v hv).map
    (Embedding.induce (C ∪ {q})).toHom).concat (W v hv).property.2.2
  obtain ⟨hAu, hAui, hAulen, hAusupp⟩ := closing_keyed_prefix_to_witness G B C q hs L W P u hu
  obtain ⟨hAv, hAvi, hAvlen, hAvsupp⟩ := closing_keyed_prefix_to_witness G B C q hs L W P v hv
  have hnoprefix : ∀ x ∈ Ku.support, ¬ G.Adj x b := by
    intro x hx
    obtain ⟨i, hix, hi, _⟩ := grading_route_keyed_prefix_listed G B C q hs L P u hu x hx
    exact fun h => key_minimality G B C q hs L v hv i (lt_of_le_of_lt hi horder)
      b hb hbv (hix.symm ▸ h)
  have hfreshAu : b ∉ Au.support := by
    intro hx
    rcases hAusupp b hx with hx | hx
    · exact hbcq hx
    · exact hbz hx
  have hpar := congrArg Fin.val he.2
  rw [grading_route_parity_keyed G B C q hs L W P u hu,
    grading_route_parity_keyed G B C q hs L W P v hv] at hpar
  by_cases hzb : G.Adj z b
  · have hno : ∀ x ∈ Au.support, G.Adj x b → x = z := by
      intro x hx hxb
      simp only [Au, Walk.support_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hx
      exact hx.elim (fun hx => (hnoprefix x hx hxb).elim) id
    obtain ⟨hS2, hS2i⟩ := isPath_and_isInduced_concat_of_no_chord Au hAu hAui
      hfreshAu hzb hno
    refine ⟨b, z, hb, hz, hbz, hbv, hzu, Av, Au.concat hzb,
      hAv, hAvi, hS2, hS2i, ?_, ?_, ?_⟩
    · intro heq
      have hlenAv : Av.length = keyDepth G B C q hs L v hv + 1 := hAvlen
      have hlenAu' : Au.length = keyDepth G B C q hs L u hu + 1 := hAulen
      have hlenAu : (Au.concat hzb).length = Au.length + 1 :=
        Walk.length_concat Au hzb
      have heq' : (keyDepth G B C q hs L v hv + 1) % 2 =
          (keyDepth G B C q hs L u hu + 1 + 1) % 2 :=
        (congrArg (· % 2) hlenAv).symm.trans
          (heq.trans ((congrArg (· % 2) hlenAu).trans
            (congrArg (fun n => (n + 1) % 2) hlenAu')))
      omega
    · intro x hx
      rcases hAvsupp x hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr (Set.mem_insert b {z})
    · intro x hx
      rcases (mem_support_concat_iff Au hzb x).mp hx with hx | rfl
      · rcases hAusupp x hx with hx | rfl
        · exact Or.inl hx
        · exact Or.inr (Set.mem_insert_of_mem b (Set.mem_singleton z))
      · exact Or.inr (Set.mem_insert b {z})
  · let D := (gradingRoute G B C q hs L W P u).concat he.1
    obtain ⟨_, _, hD, hDi, _, hDlen, _, _, _⟩ :=
      allowed_edge_keyed_keyed_routes G B C q hs L W P u v hu hv he
    have hDsupp : ∀ x ∈ D.support, x ∈ C ∪ {q} ∨ x = z := by
      intro x hx
      rcases (mem_support_concat_iff (gradingRoute G B C q hs L W P u)
        he.1 x).mp hx with hx | rfl
      · rcases (grading_route_keyed_support_iff G B C q hs L W P u hu x).mp hx with
          (hx | hx) | rfl
        · rw [Walk.support_map, List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact Or.inl y.property
        · exact Or.inr hx
        · exact Or.inl (Or.inl u.property.1)
      · exact Or.inl (Or.inl v.property.1)
    have hfreshD : b ∉ D.support := by
      intro hx
      exact (hDsupp b hx).elim hbcq hbz
    have hno : ∀ x ∈ D.support, G.Adj x b → x = v.val := by
      intro x hx hxb
      rcases (mem_support_concat_iff (gradingRoute G B C q hs L W P u)
        he.1 x).mp hx with hx | hx
      · rcases (grading_route_keyed_support_iff G B C q hs L W P u hu x).mp hx with
          (hx | hx) | hx
        · exact (hnoprefix x hx hxb).elim
        · have hxz : x = z := hx
          exact (hzb (hxz ▸ hxb)).elim
        · exact (hnobu (hx ▸ hxb).symm).elim
      · exact hx
    obtain ⟨hS2, hS2i⟩ := isPath_and_isInduced_concat_of_no_chord D hD hDi
      hfreshD hbv.symm hno
    refine ⟨b, z, hb, hz, hbz, hbv, hzu, Av, D.concat hbv.symm,
      hAv, hAvi, hS2, hS2i, ?_, ?_, ?_⟩
    · intro heq
      have hlenAv : Av.length = keyDepth G B C q hs L v hv + 1 := hAvlen
      have hlenD' : D.length = keyDepth G B C q hs L u hu + 3 := hDlen
      have hlenD : (D.concat hbv.symm).length = D.length + 1 :=
        Walk.length_concat D hbv.symm
      have heq' : (keyDepth G B C q hs L v hv + 1) % 2 =
          (keyDepth G B C q hs L u hu + 3 + 1) % 2 :=
        (congrArg (· % 2) hlenAv).symm.trans
          (heq.trans ((congrArg (· % 2) hlenD).trans
            (congrArg (fun n => (n + 1) % 2) hlenD')))
      omega
    · intro x hx
      rcases hAvsupp x hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr (Set.mem_insert b {z})
    · intro x hx
      simp only [Walk.support_concat, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hx
      rcases hx with hx | rfl
      · rcases hDsupp x hx with hx | rfl
        · exact Or.inl hx
        · exact Or.inr (Set.mem_insert_of_mem b (Set.mem_singleton z))
      · exact Or.inr (Set.mem_insert b {z})

/-- The KK closing case chooses the two actual key witnesses and produces
induced paths of opposite parity to one of them. -/
theorem closing_keyed_keyed_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hu : is_keyed G B C q hs u) (hv : is_keyed G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v) :
    ∃ b z : V, b ∈ B ∧ z ∈ B ∧ b ≠ z ∧
      ((G.Adj b v.val ∧ G.Adj z u.val) ∨ (G.Adj b u.val ∧ G.Adj z v.val)) ∧
      ∃ S1 S2 : G.Walk q b,
        S1.IsPath ∧ S1.toSubgraph.IsInduced ∧ S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
        S1.length % 2 ≠ S2.length % 2 ∧
        (∀ x ∈ S1.support, x ∈ C ∪ {q} ∪ {b, z}) ∧
        (∀ x ∈ S2.support, x ∈ C ∪ {q} ∪ {b, z}) := by
  have hne : keyIndex G B C q hs L u hu ≠ keyIndex G B C q hs L v hv := by
    intro h
    have hm : (keyVertex G B C q hs L u hu).val =
        (keyVertex G B C q hs L v hv).val := by
      unfold keyVertex
      rw [h]
    have hmbv : G.Adj (keyVertex G B C q hs L u hu).val (W v hv).val := by
      rw [hm]
      exact (W v hv).property.2.2
    exact (exists_even_walk_le_four_and_not_adj_of_common_key hs.1
      (W u hu).property.2.1 (W u hu).property.2.2
      (W v hv).property.2.1 hmbv).2 he.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨b, z, hb, hz, hbz, hbv, hzu, S1, S2, hpaths⟩ :=
      closing_keyed_keyed_ordered G B C q hs L W P u v hu hv he hlt
    exact ⟨b, z, hb, hz, hbz, Or.inl ⟨hbv, hzu⟩, S1, S2, hpaths⟩
  · have he' : gradingAllowedEdge G B C q hs L W P v u := ⟨he.1.symm, he.2.symm⟩
    obtain ⟨b, z, hb, hz, hbz, hbu, hzv, S1, S2, hpaths⟩ :=
      closing_keyed_keyed_ordered G B C q hs L W P v u hv hu he' hgt
    exact ⟨b, z, hb, hz, hbz, Or.inr ⟨hbu, hzv⟩, S1, S2, hpaths⟩

end TPerfect.Internal
end
