/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRetainedCover
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingRoutePrefix
import TPerfect.Internal.GradingStageFacts

/-! The old anchor is excluded from the retained cover (the source manuscript). -/

public section
namespace TPerfect.Internal

/-- Clause (f) of Route to a vertex, with the depth-one neighbour derived internally. -/
theorem grading_route_old_anchor_excluded {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    q ∉ gradingRetainedCover G B C q hs L z := by
  classical
  let zU : ↥(C ∪ {q}) := ⟨z.val, Or.inl z.property.1⟩
  let qU : ↥(C ∪ {q}) := ⟨q, Or.inr (Set.mem_singleton q)⟩
  have hsix : 6 ≤ internalDepth G C q hs.2.2.2 zU :=
    grading_far_internal_depth_ge_six G C q hs.2.2.2
      ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  obtain ⟨p, hp⟩ := (hs.2.2.2 qU zU).exists_walk_length_eq_dist
  have hpdepth : p.length = internalDepth G C q hs.2.2.2 zU := hp
  have hlength : 1 ≤ p.length := by omega
  let x := p.getVert 1
  have hxdepth : internalDepth G C q hs.2.2.2 x = 1 :=
    grading_shortest_prefix_depth G C q hs.2.2.2 zU p hpdepth 1 hlength
  have hqx : G.Adj q x.val := by
    have h := p.adj_getVert_succ (i := 0) (by omega)
    change G.Adj (p.getVert 0).val (p.getVert (0 + 1)).val at h
    simpa only [Nat.zero_add, SimpleGraph.Walk.getVert_zero] using h
  intro hq
  by_cases hpz : is_plain G B C q hs z
  · simp only [gradingRetainedCover, dite_eq_left hpz, Set.mem_ofPred_eq] at hq
    apply hq.2 x _ hqx
    change internalDepth G C q hs.2.2.2 x ≤
      internalDepth G C q hs.2.2.2 zU - 3
    omega
  · simp only [gradingRetainedCover, dite_eq_right hpz, Set.mem_ofPred_eq] at hq
    have hseven := grading_stage_ge_seven_of_keyed G B C q hs L z hpz
    rw [grading_stage_eq_key_depth_add_three G B C q hs L z hpz] at hseven
    have hkey : 4 ≤ keyDepth G B C q hs L z hpz := by omega
    have hxmax : internalDepth G C q hs.2.2.2 x <
        maxInternalDepth G C q hs.2.2.2 := by
      have hzmax : internalDepth G C q hs.2.2.2 zU ≤
          maxInternalDepth G C q hs.2.2.2 :=
        Finset.le_sup' _ (Finset.mem_univ zU)
      omega
    let i : Fin L.length := L.enumeration.symm ⟨x, hxmax⟩
    have hix : (L.enumeration i).val = x :=
      congrArg Subtype.val (L.enumeration.apply_symm_apply ⟨x, hxmax⟩)
    have hik : i ≤ keyIndex G B C q hs L z hpz := by
      apply le_of_lt
      apply GradingListing.index_lt_of_depth_lt G C q hs.2.2.2 L
      rw [hix, hxdepth]
      change 1 < keyDepth G B C q hs L z hpz
      omega
    exact hq.2 i hik (hix.symm ▸ hqx)

end TPerfect.Internal
