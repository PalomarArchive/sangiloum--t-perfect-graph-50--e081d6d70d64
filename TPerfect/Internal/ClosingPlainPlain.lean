module

public import TPerfect.GradingAllowedEdge
import TPerfect.Internal.AllowedEdgePlainPlain
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingRoutePlain
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.OddClosedWalk
import Mathlib.Combinatorics.SimpleGraph.Walks.Subwalks

/-! The plain–plain closing paths, the source manuscript. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal
open SimpleGraph

/-- An initial segment of an induced path is induced. -/
theorem closing_take_isInduced {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hind : p.toSubgraph.IsInduced) (n : ℕ) :
    (p.take n).toSubgraph.IsInduced := by
  intro x hx y hy hxy
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((p.take n).mem_verts_toSubgraph.mp hx)
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((p.take n).mem_verts_toSubgraph.mp hy)
  have hin : i ≤ n := by rw [Walk.take_length] at hi; exact hi.trans (min_le_left _ _)
  have hjn : j ≤ n := by rw [Walk.take_length] at hj; exact hj.trans (min_le_left _ _)
  have hil : i ≤ p.length := by rw [Walk.take_length] at hi; exact hi.trans (min_le_right _ _)
  have hjl : j ≤ p.length := by rw [Walk.take_length] at hj; exact hj.trans (min_le_right _ _)
  simp only [Walk.take_getVert, Nat.min_eq_right hin, Nat.min_eq_right hjn] at hxy ⊢
  have hedge := hind (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
    (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support j)) hxy
  obtain ⟨k, hk, hkl⟩ := p.toSubgraph_adj_iff.mp hedge
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hk
  rcases hk with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
  · have hki' := hp.getVert_injOn (by exact Nat.le_of_lt hkl) hil hki
    have hkj' := hp.getVert_injOn (Nat.succ_le_of_lt hkl) hjl hkj
    have hij : i + 1 = j := by omega
    have hn : i < (p.take n).length := by omega
    have hh := (p.take n).toSubgraph_adj_getVert hn
    simpa only [Walk.take_getVert, Nat.min_eq_right hin, hij, Nat.min_eq_right hjn] using hh
  · have hkj' := hp.getVert_injOn (by exact Nat.le_of_lt hkl) hjl hkj
    have hki' := hp.getVert_injOn (Nat.succ_le_of_lt hkl) hil hki
    have hji : j + 1 = i := by omega
    have hn : j < (p.take n).length := by omega
    have hh := ((p.take n).toSubgraph_adj_getVert hn).symm
    simpa only [Walk.take_getVert, Nat.min_eq_right hjn, hji, Nat.min_eq_right hin] using hh

/-- Attach at the first neighbour. Excluding neighbours before the last four
vertices makes all attachment lengths have the same parity under odd girth 15. -/
theorem closing_attach_near_end {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hg : OddGirthAtLeast G 15) {q v b : V} (p : G.Walk q v)
    (hp : p.IsPath) (hind : p.toSubgraph.IsInduced) (hb : b ∉ p.support)
    (hvb : G.Adj v b)
    (hearly : ∀ i, i + 3 < p.length → ¬ G.Adj (p.getVert i) b) :
    ∃ S : G.Walk q b, S.IsPath ∧ S.toSubgraph.IsInduced ∧
      S.length % 2 = (p.length + 1) % 2 ∧
      (∀ x ∈ S.support, x ∈ p.support ∨ x = b) := by
  classical
  have hex : ∃ i, i ≤ p.length ∧ G.Adj (p.getVert i) b :=
    ⟨p.length, le_rfl, by simpa only [Walk.getVert_length] using hvb⟩
  let i := Nat.find hex
  have hi : i ≤ p.length ∧ G.Adj (p.getVert i) b := Nat.find_spec hex
  have hmin : ∀ j < i, ¬ (j ≤ p.length ∧ G.Adj (p.getVert j) b) :=
    fun j hj => Nat.find_min hex hj
  have hgap : p.length - i ≤ 3 := by
    by_contra hn
    exact hearly i (by omega) hi.2
  have hpar : i % 2 = p.length % 2 := by
    by_contra hne
    let w : G.Walk (p.getVert i) (p.getVert i) :=
      (p.drop i).append (.cons hvb (.cons hi.2.symm .nil))
    have hw : w.length = p.length - i + 2 := by
      simp only [w, Walk.length_append, Walk.drop_length, Walk.length_cons, Walk.length_nil]
    have ho : Odd w.length := Nat.odd_iff.mpr (by omega)
    obtain ⟨z, c, hc, hoc, hle⟩ := exists_odd_cycle_le_of_odd_closed_walk G w ho
    have hg' := hg z c hc hoc
    omega
  have hsub : ∀ x ∈ (p.take i).support, x ∈ p.support := by
    intro x hx
    rw [Walk.take_support_eq_support_take_succ] at hx
    exact List.mem_of_mem_take hx
  have hno : ∀ x ∈ (p.take i).support, G.Adj x b → x = p.getVert i := by
    intro x hx hxb
    obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have hji : j ≤ i := by rw [Walk.take_length] at hjle; exact hjle.trans (min_le_left _ _)
    have hjx : p.getVert j = x := by simpa only [Walk.take_getVert, Nat.min_eq_right hji] using hj
    have hji' : j = i := by
      by_contra hne
      exact hmin j (by omega) ⟨by omega, hjx.symm ▸ hxb⟩
    exact hjx.symm.trans (congrArg p.getVert hji')
  obtain ⟨hpath, hind'⟩ := isPath_and_isInduced_concat_of_no_chord (p.take i)
    (Walk.isPath_of_isSubwalk (p.isSubwalk_take i) hp)
    (closing_take_isInduced p hp hind i) (fun hx => hb (hsub b hx)) hi.2 hno
  refine ⟨(p.take i).concat hi.2, hpath, hind', ?_, ?_⟩
  · rw [Walk.length_concat, Walk.take_length, Nat.min_eq_left hi.1]
    omega
  · intro x hx
    simp only [Walk.support_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (fun hx => Or.inl (hsub x hx)) Or.inr

/-- The PP closing case produces two induced paths to the same covering vertex. -/
theorem closing_plain_plain_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hu : is_plain G B C q hs u) (hv : is_plain G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v) :
    ∃ b : V, b ∈ B ∧ G.Adj b v.val ∧ ∃ S1 S2 : G.Walk q b,
      S1.IsPath ∧ S1.toSubgraph.IsInduced ∧
      S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
      S1.length % 2 ≠ S2.length % 2 ∧
      (∀ x ∈ S1.support, x ∈ C ∪ {q} ∪ {b}) ∧
      (∀ x ∈ S2.support, x ∈ C ∪ {q} ∪ {b}) := by
  classical
  obtain ⟨b, hb, hbv⟩ := hs.2.2.1.2 v.val v.property.1
  have hbq : b ≠ q := by
    intro h
    have hd := G.edist_eq_one_iff_adj.mpr (h ▸ hbv)
    have hf := v.property.2
    rw [hd] at hf
    norm_num at hf
  have hbcq : b ∉ C ∪ {q} := by
    rintro (hc | heq)
    · exact Set.disjoint_left.mp hs.2.2.1.1 hb hc
    · exact hbq heq
  let t := internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩
  have ht : 6 ≤ t := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨v.val, v.property.1, not_le.mpr v.property.2⟩
  let A := gradingRoute G B C q hs L W P v
  let D := (gradingRoute G B C q hs L W P u).concat he.1
  have hd := allowed_edge_plain_plain_depth_eq G B C q hs L W P u v hu hv he
  obtain ⟨ha, hai, hdpath, hdi, halen, hdlen, _, _, _⟩ :=
    allowed_edge_plain_plain_routes G B C q hs L W P u v hu hv he
  have hsupport (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
      (hz : is_plain G B C q hs z) :
      ∀ x ∈ (gradingRoute G B C q hs L W P z).support, x ∈ C ∪ {q} := by
    intro x hx
    rcases (grading_route_plain_support_iff G B C q hs L W P z hz x).mp hx with
      hx | rfl
    · rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.property
    · exact Or.inl z.property.1
  have hAsupp : ∀ x ∈ A.support, x ∈ C ∪ {q} := hsupport v hv
  have hDsupp : ∀ x ∈ D.support, x ∈ C ∪ {q} := by
    intro x hx
    simp only [D, Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    exact hx.elim (hsupport u hu x) (fun h => h ▸ Or.inl v.property.1)
  have hearlyRoute (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
      (hz : is_plain G B C q hs z)
      (hzdepth : internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ = t)
      (i : ℕ) (hi : i ≤ t - 3) :
      ¬ G.Adj ((gradingRoute G B C q hs L W P z).getVert i) b := by
    let p := (P.1 z hz).val
    have hlen : p.length = t - 1 := by
      rw [(P.1 z hz).property.2,
        (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hz).2.1,
        hzdepth]
    have hip : i ≤ p.length := by omega
    have hiplt : i < (P.1 z hz).val.length := by change i < p.length; omega
    have hpos : (gradingRoute G B C q hs L W P z).getVert i = (p.getVert i).val := by
      have he : G.Adj (parentVertex G B C q hs L z hz).val z.val :=
        (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hz).1
      have hroute : gradingRoute G B C q hs L W P z =
          (p.map (Embedding.induce (C ∪ {q})).toHom).concat he := by
        simp [gradingRoute, hz, p]
      rw [hroute]
      rw [Walk.concat_eq_append]
      have hget :
          ((p.map (Embedding.induce (C ∪ {q})).toHom).append
            (Walk.cons he Walk.nil)).getVert i =
            (p.map (Embedding.induce (C ∪ {q})).toHom).getVert i := by
        exact (Walk.getVert_append' _ _ i).trans
          (if_pos (by simpa only [Walk.length_map] using hip))
      exact hget.trans (Walk.getVert_map _ _ _)
    rw [hpos]
    exact fun h => hv b hb hbv (p.getVert i)
      (by rw [grading_shortest_prefix_depth G C q hs.2.2.2 _ p
        (P.1 z hz).property.2 i hip]; exact hi) h.symm
  have hea : ∀ i, i + 3 < A.length → ¬ G.Adj (A.getVert i) b := by
    intro i hi
    exact hearlyRoute v hv rfl i (by change i + 3 < (gradingRoute G B C q hs L W P v).length at hi; rw [halen] at hi; omega)
  have hed : ∀ i, i + 3 < D.length → ¬ G.Adj (D.getVert i) b := by
    intro i hi
    have hit : i ≤ t - 3 := by change i + 3 < _ at hi; rw [hdlen] at hi; omega
    have hile : i < (gradingRoute G B C q hs L W P u).length := by
      rw [grading_route_length_plain G B C q hs L W P u hu, hd]
      omega
    simp only [D, Walk.concat_eq_append, Walk.getVert_append, if_pos hile]
    exact hearlyRoute u hu hd i hit
  obtain ⟨S1, h1, hi1, hl1, hs1⟩ := closing_attach_near_end hs.1 A ha hai
    (fun hx => hbcq (hAsupp b hx)) hbv.symm hea
  obtain ⟨S2, h2, hi2, hl2, hs2⟩ := closing_attach_near_end hs.1 D hdpath hdi
    (fun hx => hbcq (hDsupp b hx)) hbv.symm hed
  refine ⟨b, hb, hbv, S1, S2, h1, hi1, h2, hi2, ?_, ?_, ?_⟩
  · rw [hl1, hl2]
    change ((gradingRoute G B C q hs L W P v).length + 1) % 2 ≠
      (((gradingRoute G B C q hs L W P u).concat he.1).length + 1) % 2
    rw [halen, hdlen]
    omega
  · intro x hx
    exact (hs1 x hx).elim (fun h => Or.inl (hAsupp x h)) (fun h => Or.inr h)
  · intro x hx
    exact (hs2 x hx).elim (fun h => Or.inl (hDsupp x h)) (fun h => Or.inr h)

end TPerfect.Internal
end
