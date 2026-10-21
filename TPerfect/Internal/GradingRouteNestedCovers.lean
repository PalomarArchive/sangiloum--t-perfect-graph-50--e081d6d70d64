/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRetainedCover
public import TPerfect.GradingEarlier
import TPerfect.Internal.GradingStageFacts
import TPerfect.Internal.GradingListingFacts
import TPerfect.Internal.GradingFarLevels
import Mathlib.Tactic

/-! Nested retained covers, Route to a vertex clause (e), the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Retained covers decrease along the strict grading block order. -/
theorem grading_route_nested_covers {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    ∀ z' : {z' : V // z' ∈ C ∧ 5 < G.edist q z'},
      grading_earlier G B C q hs L z z' →
      gradingRetainedCover G B C q hs L z' ⊆ gradingRetainedCover G B C q hs L z := by
  classical
  intro w he b hb
  have hstage : gradingStage G B C q hs L z ≤ gradingStage G B C q hs L w := by
    have horder := he
    rw [grading_earlier, Prod.lex_def] at horder
    exact horder.elim le_of_lt (fun h => le_of_eq h.1)
  have hkey (v : {v : V // v ∈ C ∧ 5 < G.edist q v})
      (hk : is_keyed G B C q hs v) :
      keyDepth G B C q hs L v hk = internalDepth G C q hs.2.2.2
        (L.enumeration (keyIndex G B C q hs L v hk)).val :=
    (key_depth_characterization G B C q hs L v hk _).mpr
      ⟨keyIndex G B C q hs L v hk,
        (key_index_characterization G B C q hs L v hk _).mp rfl, rfl⟩
  by_cases hpz : is_plain G B C q hs z
  · simp only [gradingRetainedCover, dite_eq_left hpz, Set.mem_ofPred_eq]
    by_cases hpw : is_plain G B C q hs w
    · simp only [gradingRetainedCover, dite_eq_left hpw, Set.mem_ofPred_eq] at hb
      rw [grading_stage_eq_depth_of_plain G B C q hs L z hpz,
        grading_stage_eq_depth_of_plain G B C q hs L w hpw] at hstage
      exact ⟨hb.1, fun v hv => hb.2 v (hv.trans (Nat.sub_le_sub_right hstage 3))⟩
    · simp only [gradingRetainedCover, dite_eq_right hpw, Set.mem_ofPred_eq] at hb
      have horder := he
      simp only [grading_earlier, gradingBlockCode, dite_eq_left hpz, dite_eq_right hpw,
        Prod.lex_def] at horder
      have hstrict : gradingStage G B C q hs L z < gradingStage G B C q hs L w := by
        rcases horder with hlt | ⟨_, htag⟩
        · exact hlt
        · rcases htag with hlt | ⟨heq, _⟩ <;> omega
      rw [grading_stage_eq_depth_of_plain G B C q hs L z hpz,
        grading_stage_eq_key_depth_add_three G B C q hs L w hpw] at hstrict
      have hsix := grading_far_internal_depth_ge_six G C q hs.2.2.2
        ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
      change 6 ≤ internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ at hsix
      refine ⟨hb.1, ?_⟩
      intro v hv
      have hlt : internalDepth G C q hs.2.2.2 v < keyDepth G B C q hs L w hpw := by
        omega
      have hvmax : internalDepth G C q hs.2.2.2 v < maxInternalDepth G C q hs.2.2.2 := by
        rw [hkey w hpw] at hlt
        exact hlt.trans (L.enumeration (keyIndex G B C q hs L w hpw)).property
      let i := L.enumeration.symm ⟨v, hvmax⟩
      have hi : (L.enumeration i).val = v :=
        congrArg Subtype.val (L.enumeration.apply_symm_apply ⟨v, hvmax⟩)
      have hindex : i < keyIndex G B C q hs L w hpw :=
        GradingListing.index_lt_of_depth_lt G C q hs.2.2.2 L i _
          (by rw [hi, ← hkey w hpw]; exact hlt)
      simpa only [hi] using hb.2 i hindex.le
  · simp only [gradingRetainedCover, dite_eq_right hpz, Set.mem_ofPred_eq]
    by_cases hpw : is_plain G B C q hs w
    · simp only [gradingRetainedCover, dite_eq_left hpw, Set.mem_ofPred_eq] at hb
      rw [grading_stage_eq_key_depth_add_three G B C q hs L z hpz,
        grading_stage_eq_depth_of_plain G B C q hs L w hpw] at hstage
      refine ⟨hb.1, ?_⟩
      intro i hi
      apply hb.2 (L.enumeration i).val
      have hdepth : internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤
          keyDepth G B C q hs L z hpz := by
        rw [hkey z hpz]
        exact L.depth_monotone hi
      omega
    · simp only [gradingRetainedCover, dite_eq_right hpw, Set.mem_ofPred_eq] at hb
      have horder := he
      simp only [grading_earlier, gradingBlockCode, dite_eq_right hpz, dite_eq_right hpw,
        Prod.lex_def, lt_self_iff_false, false_or, true_and] at horder
      have hindex : keyIndex G B C q hs L z hpz < keyIndex G B C q hs L w hpw := by
        rcases horder with hlt | ⟨_, hlt⟩
        · by_contra hn
          have hreverse := grading_stage_le_of_key_index_le G B C q hs L w z hpw hpz
            (le_of_not_gt hn)
          omega
        · exact hlt
      exact ⟨hb.1, fun i hi => hb.2 i (hi.trans hindex.le)⟩

end TPerfect.Internal
end
