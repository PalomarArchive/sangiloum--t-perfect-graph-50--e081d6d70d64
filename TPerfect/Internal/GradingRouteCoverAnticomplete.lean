/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRoutes
public import TPerfect.GradingRetainedCover
public import TPerfect.ClosedBall
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingRoutePlain
import TPerfect.Internal.GradingRouteKeyed
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingFarLevels
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Combinatorics.SimpleGraph.Metric
import Lean.Elab.Tactic.Omega

/-! Clause (c) of Route to a vertex (the source manuscript).
The plain case uses the actual suffix walk to bound ambient distance. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal

open SimpleGraph

/-- The retained cover is anticomplete to the route outside the ambient radius-two ball. -/
theorem grading_route_cover_anticomplete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    let R := gradingRoute G B C q hs L W P z
    let Bz := gradingRetainedCover G B C q hs L z
    ∀ b ∈ Bz, ∀ x ∈ ({v : V | v ∈ R.support} \ closedBall G z.val 2),
      ¬ G.Adj b x := by
  classical
  dsimp only
  intro b hb x hx
  obtain ⟨hx, hfar⟩ := hx
  change ¬ G.edist z.val x ≤ (2 : ℕ∞) at hfar
  have hxz : x ≠ z.val := by
    intro he
    apply hfar
    rw [he, G.edist_self]
    exact bot_le
  by_cases hp : is_plain G B C q hs z
  · simp only [gradingRetainedCover, dite_eq_left hp, Set.mem_ofPred_eq] at hb
    change x ∈ (gradingRoute G B C q hs L W P z).support at hx
    have hprefix :=
      ((grading_route_plain_support_iff G B C q hs L W P z hp x).mp hx).resolve_right hxz
    rw [Walk.support_map, List.mem_map] at hprefix
    obtain ⟨v, hv, hvx⟩ := hprefix
    have hvx' : v.val = x := hvx
    let p := (P.1 z hp).val
    let m := parentVertex G B C q hs L z hp
    let t := internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩
    have hlen : p.length = internalDepth G C q hs.2.2.2 m := (P.1 z hp).property.2
    have htotal : p.length + 1 = t := by
      have hparent :=
        (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hp).2.1
      have hsix := grading_far_internal_depth_ge_six G C q hs.2.2.2
        ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
      change 6 ≤ t at hsix
      rw [hlen, hparent]
      omega
    obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    change p.getVert j = v at hj
    change j ≤ p.length at hjlen
    have hdepth := grading_shortest_prefix_depth G C q hs.2.2.2 m p hlen j hjlen
    have hmz : G.Adj m.val z.val := by
      change G.Adj (parentVertex G B C q hs L z hp).val z.val
      obtain ⟨i, hi, he⟩ :=
        (parent_vertex_characterization G B C q hs L z hp _).mp rfl
      exact he ▸ hi.1
    have hdist : G.edist z.val x ≤ ((p.length - j + 1 : ℕ) : ℕ∞) := by
      have h := G.edist_le
        (((p.drop j).map (Embedding.induce (C ∪ {q})).toHom).concat hmz).reverse
      change G.edist z.val (p.getVert j).val ≤ _ at h
      simpa only [Walk.length_reverse, Walk.length_concat, Walk.length_map,
        Walk.drop_length, hj, hvx'] using h
    have hjbound : j ≤ t - 3 := by
      have hlong : 2 < p.length - j + 1 := by
        by_contra hn
        have hle : p.length - j + 1 ≤ 2 := by omega
        exact hfar (hdist.trans (by exact_mod_cast hle))
      omega
    apply hvx' ▸ hb.2 v
    rw [← hj, hdepth]
    exact hjbound
  · have hk : is_keyed G B C q hs z := hp
    simp only [gradingRetainedCover, dite_eq_right hp, Set.mem_ofPred_eq] at hb
    change x ∈ (gradingRoute G B C q hs L W P z).support at hx
    rcases (grading_route_keyed_support_iff G B C q hs L W P z hk x).mp hx with
      (hx | hxb) | hxz'
    · obtain ⟨i, hix, hi, _⟩ := (grading_routes G B C q hs L W P z).2.2.2 hk |>.1 x hx
      exact hix ▸ hb.2 i hi
    · exfalso
      apply hfar
      have hadj : G.Adj z.val x := hxb ▸ (W z hk).property.2.1.symm
      exact (G.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)).trans (by norm_num)
    · exact (hxz hxz').elim

end TPerfect.Internal
end
