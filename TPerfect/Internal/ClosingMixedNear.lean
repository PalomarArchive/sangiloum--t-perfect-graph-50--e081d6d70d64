module

public import TPerfect.GradingAllowedEdge
public import TPerfect.KeyDepth
import TPerfect.GradingRoutes
import TPerfect.Internal.AllowedEdgeMixedTargetKeyedNear
import TPerfect.Internal.ClosingPlainPlain
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingListingFacts
import TPerfect.Internal.GradingFarLevels

/-! The near plain–keyed closing case, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- In the near mixed case the two closing paths end at the actual keyed witness. -/
theorem closing_mixed_near_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (x y : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hx : is_plain G B C q hs x) (hy : is_keyed G B C q hs y)
    (he : gradingAllowedEdge G B C q hs L W P x y)
    (hnear : keyDepth G B C q hs L y hy + 2 =
      internalDepth G C q hs.2.2.2 ⟨x.val, Or.inl x.property.1⟩) :
    ∃ b : V, b ∈ B ∧ G.Adj b y.val ∧ ∃ S1 S2 : G.Walk q b,
      S1.IsPath ∧ S1.toSubgraph.IsInduced ∧
      S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
      S1.length % 2 ≠ S2.length % 2 ∧
      (∀ z ∈ S1.support, z ∈ C ∪ {q} ∪ {b}) ∧
      (∀ z ∈ S2.support, z ∈ C ∪ {q} ∪ {b}) := by
  classical
  let b := (W y hy).val
  have hb : b ∈ B := (W y hy).property.1
  have hby : G.Adj b y.val := (W y hy).property.2.1
  have hmb : G.Adj (keyVertex G B C q hs L y hy).val b := (W y hy).property.2.2
  have hbq : b ≠ q := by
    intro h
    have hd := G.edist_eq_one_iff_adj.mpr (h ▸ hby)
    have hf := y.property.2
    rw [hd] at hf
    norm_num at hf
  have hbcq : b ∉ C ∪ {q} := by
    rintro (hc | heq)
    · exact Set.disjoint_left.mp hs.2.2.1.1 hb hc
    · exact hbq heq
  let r := keyDepth G B C q hs L y hy
  let t := internalDepth G C q hs.2.2.2 ⟨x.val, Or.inl x.property.1⟩
  have ht : 6 ≤ t := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨x.val, x.property.1, not_le.mpr x.property.2⟩
  let py := (P.2 y hy).val
  let Ry := py.map (Embedding.induce (C ∪ {q})).toHom
  have hRysupp : ∀ z ∈ Ry.support, z ∈ C ∪ {q} := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact w.property
  have hRyPath := grading_shortest_prefix_isPath G C q hs.2.2.2 _ py
    (P.2 y hy).property.2
  have hRyInd := grading_shortest_prefix_isInduced G C q hs.2.2.2 _ py
    (P.2 y hy).property.2
  have hry := grading_routes G B C q hs L W P y
  have hnoRy : ∀ z ∈ Ry.support, G.Adj z b → z = (keyVertex G B C q hs L y hy).val := by
    intro z hz hzb
    exact ((hry.2.2.2 hy).2.1 z hz).mp hzb
  obtain ⟨h1, hi1⟩ := isPath_and_isInduced_concat_of_no_chord Ry hRyPath hRyInd
    (fun hz => hbcq (hRysupp b hz)) hmb hnoRy
  let S1 := Ry.concat hmb
  have hlen1 : S1.length = r + 1 := by
    rw [Walk.length_concat, Walk.length_map, (P.2 y hy).property.2]
    rfl
  let D := (gradingRoute G B C q hs L W P x).concat he.1
  obtain ⟨_, _, hD, hiD, _, hlenD, _, _, _⟩ :=
    allowed_edge_mixed_target_keyed_near_routes G B C q hs L W P x y hx hy he hnear
  have hxsupp : ∀ z ∈ (gradingRoute G B C q hs L W P x).support, z ∈ C ∪ {q} := by
    intro z hz
    rw [gradingRoute] at hz
    simp only [dif_pos hx, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact w.property
    · exact Or.inl x.property.1
  have hDsupp : ∀ z ∈ D.support, z ∈ C ∪ {q} := by
    intro z hz
    simp only [D, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hz
    exact hz.elim (hxsupp z) (fun h => h ▸ Or.inl y.property.1)
  let px := (P.1 x hx).val
  have hpxlen : px.length = t - 1 := by
    rw [(P.1 x hx).property.2,
      (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L x hx).2.1]
  have hearly : ∀ i, i + 3 < D.length → ¬ G.Adj (D.getVert i) b := by
    intro i hi
    have hit : i ≤ t - 3 := by
      change i + 3 < ((gradingRoute G B C q hs L W P x).concat he.1).length at hi
      rw [hlenD] at hi
      omega
    have hip : i ≤ px.length := by omega
    have hiplt : i < (P.1 x hx).val.length := by change i < px.length; omega
    have hrouteLen : (gradingRoute G B C q hs L W P x).length = t := by
      rw [gradingRoute, dif_pos hx, Walk.length_concat, Walk.length_map]
      change px.length + 1 = t
      omega
    have hiR : i < (gradingRoute G B C q hs L W P x).length := by rw [hrouteLen]; omega
    have hpos : D.getVert i = (px.getVert i).val := by
      simp only [D, Walk.concat_eq_append, Walk.getVert_append, if_pos hiR]
      rw [gradingRoute, dif_pos hx, Walk.concat_eq_append, Walk.getVert_append]
      simp only [Walk.length_map, if_pos hiplt, Walk.getVert_map]
      rfl
    have hid := grading_shortest_prefix_depth G C q hs.2.2.2 _ px
      (P.1 x hx).property.2 i hip
    have hless : internalDepth G C q hs.2.2.2 (px.getVert i) < r := by
      rw [hid]
      change r + 2 = t at hnear
      omega
    have hrmax : r < maxInternalDepth G C q hs.2.2.2 :=
      (L.enumeration (keyIndex G B C q hs L y hy)).property
    let j := L.enumeration.symm ⟨px.getVert i, hless.trans hrmax⟩
    have hj : (L.enumeration j).val = px.getVert i :=
      congrArg Subtype.val (L.enumeration.apply_symm_apply _)
    have hjlt : j < keyIndex G B C q hs L y hy := by
      apply GradingListing.index_lt_of_depth_lt G C q hs.2.2.2 L
      rw [hj]
      exact hless
    rw [hpos]
    have hn := key_minimality G B C q hs L y hy j hjlt b hb hby
    simpa only [hj] using hn
  obtain ⟨S2, h2, hi2, hlen2, hs2⟩ := closing_attach_near_end hs.1 D hD hiD
    (fun hz => hbcq (hDsupp b hz)) hby.symm hearly
  refine ⟨b, hb, hby, S1, S2, h1, hi1, h2, hi2, ?_, ?_, ?_⟩
  · rw [hlen1, hlen2]
    change (r + 1) % 2 ≠ (((gradingRoute G B C q hs L W P x).concat he.1).length + 1) % 2
    rw [hlenD]
    change r + 2 = t at hnear
    change (r + 1) % 2 ≠ (t + 1 + 1) % 2
    omega
  · intro z hz
    simp only [S1, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hz
    exact hz.elim (fun h => Or.inl (hRysupp z h)) Or.inr
  · intro z hz
    exact (hs2 z hz).elim (fun h => Or.inl (hDsupp z h)) Or.inr

end TPerfect.Internal
end
