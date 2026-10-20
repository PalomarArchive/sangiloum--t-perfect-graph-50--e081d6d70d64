module

public import TPerfect.GradingAllowedEdge
public import TPerfect.KeyDepth
import TPerfect.Internal.AllowedEdgeMixedTargetPlain
import TPerfect.Internal.ClosingPlainPlain
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingBlockCore

/-! The far plain–keyed closing case, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The far mixed closing case uses a neighbour of the plain endpoint and the
fixed keyed witness, with a shortcut when the two covering vertices are adjacent. -/
theorem closing_mixed_far_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (x y : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hx : is_plain G B C q hs x) (hy : is_keyed G B C q hs y)
    (he : gradingAllowedEdge G B C q hs L W P x y)
    (hfar : keyDepth G B C q hs L y hy + 4 ≤
      internalDepth G C q hs.2.2.2 ⟨x.val, Or.inl x.property.1⟩) :
    ∃ b z : V, b ∈ B ∧ z ∈ B ∧ b ≠ z ∧ G.Adj b x.val ∧ G.Adj z y.val ∧
      ∃ S1 S2 : G.Walk q b,
        S1.IsPath ∧ S1.toSubgraph.IsInduced ∧
        S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
        S1.length % 2 ≠ S2.length % 2 ∧
        (∀ a ∈ S1.support, a ∈ C ∪ {q} ∪ {b, z}) ∧
        (∀ a ∈ S2.support, a ∈ C ∪ {q} ∪ {b, z}) := by
  classical
  obtain ⟨b, hb, hbx⟩ := hs.2.2.1.2 x.val x.property.1
  let z := (W y hy).val
  have hz : z ∈ B := (W y hy).property.1
  have hzy : G.Adj z y.val := (W y hy).property.2.1
  have hnby : ¬ G.Adj b y.val :=
    (exists_even_walk_le_two_and_not_adj_of_common_parent hs.1 hbx.symm he.1).2
  have hbz : b ≠ z := fun h => hnby (h.symm ▸ hzy)
  have hbq : b ≠ q := by
    intro h
    have hd := G.edist_eq_one_iff_adj.mpr (h ▸ hbx)
    have hf := x.property.2
    rw [hd] at hf
    norm_num at hf
  have hbcq : b ∉ C ∪ {q} := by
    rintro (hc | heq)
    · exact Set.disjoint_left.mp hs.2.2.1.1 hb hc
    · exact hbq heq
  let t := internalDepth G C q hs.2.2.2 ⟨x.val, Or.inl x.property.1⟩
  let r := keyDepth G B C q hs L y hy
  have ht : 6 ≤ t := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨x.val, x.property.1, not_le.mpr x.property.2⟩
  have hpar : t % 2 = r % 2 := by
    have hh := congrArg Fin.val he.2
    rw [grading_route_parity_plain G B C q hs L W P x hx,
      grading_route_parity_keyed G B C q hs L W P y hy] at hh
    exact hh
  have heyx : gradingAllowedEdge G B C q hs L W P y x := ⟨he.1.symm, he.2.symm⟩
  let A := gradingRoute G B C q hs L W P x
  let D := (gradingRoute G B C q hs L W P y).concat he.1.symm
  obtain ⟨hA, hiA, hD, hiD, hlenA, hlenD, _, _, _⟩ :=
    allowed_edge_mixed_target_plain_routes G B C q hs L W P y x hy hx heyx
  have hAsupp : ∀ a ∈ A.support, a ∈ C ∪ {q} := by
    intro a ha
    change a ∈ (gradingRoute G B C q hs L W P x).support at ha
    rw [gradingRoute] at ha
    simp only [dif_pos hx, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · rw [Walk.support_map, List.mem_map] at ha
      obtain ⟨w, _, rfl⟩ := ha
      exact w.property
    · exact Or.inl x.property.1
  let px := (P.1 x hx).val
  have hpxlen : px.length = t - 1 := by
    rw [(P.1 x hx).property.2,
      (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L x hx).2.1]
  have hearlyA : ∀ i, i + 3 < A.length → ¬ G.Adj (A.getVert i) b := by
    intro i hi
    have hit : i ≤ t - 3 := by
      change i + 3 < (gradingRoute G B C q hs L W P x).length at hi
      rw [hlenA] at hi
      omega
    have hip : i ≤ px.length := by omega
    have hiplt : i < (P.1 x hx).val.length := by change i < px.length; omega
    have hpos : A.getVert i = (px.getVert i).val := by
      dsimp only [A]
      rw [gradingRoute, dif_pos hx, Walk.concat_eq_append, Walk.getVert_append]
      simp only [Walk.length_map, if_pos hiplt, Walk.getVert_map]
      rfl
    rw [hpos]
    intro hadj
    apply hx b hb hbx (px.getVert i) _ hadj.symm
    rw [grading_shortest_prefix_depth G C q hs.2.2.2 _ px
      (P.1 x hx).property.2 i hip]
    exact hit
  obtain ⟨S1, h1, hi1, hl1, hs1⟩ := closing_attach_near_end hs.1 A hA hiA
    (fun ha => hbcq (hAsupp b ha)) hbx.symm hearlyA
  let py := (P.2 y hy).val
  let Ry := py.map (Embedding.induce (C ∪ {q})).toHom
  have hpylen : (P.2 y hy).val.length = r := (P.2 y hy).property.2
  have hRysupp : ∀ a ∈ Ry.support, a ∈ C ∪ {q} := by
    intro a ha
    rw [Walk.support_map, List.mem_map] at ha
    obtain ⟨w, _, rfl⟩ := ha
    exact w.property
  have hnoPrefix : ∀ a ∈ Ry.support, ¬ G.Adj a b := by
    intro a ha hadj
    rw [Walk.support_map, List.mem_map] at ha
    obtain ⟨w, hw, hwa⟩ := ha
    have hw' : w.val ∈ Ry.support := by
      rw [Walk.support_map, List.mem_map]
      exact ⟨w, hw, rfl⟩
    have hd := grading_shortest_prefix_support_depth_le G C q hs.2.2.2 _ py
      (P.2 y hy).property.2 w hw'
    have hdepth : internalDepth G C q hs.2.2.2 w ≤ t - 3 := by
      change r + 4 ≤ t at hfar
      change internalDepth G C q hs.2.2.2 w ≤ r at hd
      omega
    exact hx b hb hbx w hdepth (hwa ▸ hadj).symm
  have hDsupp : ∀ a ∈ D.support, a ∈ C ∪ {q} ∨ a = z := by
    intro a ha
    simp only [D, gradingRoute, dif_neg hy, Walk.support_concat,
      List.concat_eq_append, List.mem_append, List.mem_singleton] at ha
    rcases ha with ((ha | haz) | hay) | hax
    · exact Or.inl (hRysupp a ha)
    · exact Or.inr haz
    · exact Or.inl (hay ▸ Or.inl y.property.1)
    · exact Or.inl (hax ▸ Or.inl x.property.1)
  have hearlyD : ∀ i, i + 3 < D.length → ¬ G.Adj (D.getVert i) b := by
    intro i hi
    have hir : i < r := by
      change i + 3 < ((gradingRoute G B C q hs L W P y).concat he.1.symm).length at hi
      rw [hlenD] at hi
      omega
    have hpos : D.getVert i = (py.getVert i).val := by
      simp only [D, gradingRoute, dif_neg hy, Walk.concat_eq_append, Walk.getVert_append,
        Walk.length_append, Walk.length_cons, Walk.length_nil, Walk.length_map,
        keyedRoutePrefix, hpylen]
      simp only [if_pos (show i < r + 1 + 1 from by omega),
        if_pos (show i < r + 1 from by omega), if_pos hir, Walk.getVert_map]
      rfl
    rw [hpos]
    apply hnoPrefix
    exact Walk.mem_support_iff_exists_getVert.mpr
      ⟨i, by simp only [Ry, Walk.getVert_map]; rfl,
        by simp only [Ry, Walk.length_map]; change i ≤ (P.2 y hy).val.length; rw [hpylen]; omega⟩
  obtain ⟨S2, h2, hi2, hl2, hs2⟩ := closing_attach_near_end hs.1 D hD hiD
    (fun ha => (hDsupp b ha).elim hbcq hbz) hbx.symm hearlyD
  refine ⟨b, z, hb, hz, hbz, hbx, hzy, S1, S2, h1, hi1, h2, hi2, ?_, ?_, ?_⟩
  · rw [hl1, hl2]
    change ((gradingRoute G B C q hs L W P x).length + 1) % 2 ≠
      (((gradingRoute G B C q hs L W P y).concat he.1.symm).length + 1) % 2
    rw [hlenA, hlenD]
    change (t + 1) % 2 ≠ (r + 3 + 1) % 2
    omega
  · intro a ha
    exact (hs1 a ha).elim (fun h => Or.inl (hAsupp a h)) (fun h => Or.inr (Or.inl h))
  · intro a ha
    rcases hs2 a ha with hd | h
    · exact (hDsupp a hd).elim Or.inl (fun h => Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)

end TPerfect.Internal
end
