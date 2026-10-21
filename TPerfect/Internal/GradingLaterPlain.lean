/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingEarlier
public import TPerfect.KeyDepth
import TPerfect.Internal.GradingStageFacts
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingFarLevels
import Mathlib.Tactic

/-! The plain case of Later vertices, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- The complete plain conjunct of the Later vertices theorem. -/
theorem grading_later_plain {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    (hp : is_plain G B C q hs z) →
      ∀ w : {w : V // w ∈ C ∧ 5 < G.edist q w},
        grading_earlier G B C q hs L z w →
        internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ ≤
          internalDepth G C q hs.2.2.2 ⟨w.val, Or.inl w.property.1⟩ ∧
        (∀ i : Fin L.length, i ≤ parentIndex G B C q hs L z hp →
          ¬ G.Adj (L.enumeration i).val.val w.val) ∧
        (∀ b ∈ B, G.Adj b w.val → ∀ v : ↥(C ∪ {q}),
          internalDepth G C q hs.2.2.2 v ≤
            internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 3 →
          ¬ G.Adj b v.val) := by
  classical
  intro hp w hearlier
  let zU : ↥(C ∪ {q}) := ⟨z.val, Or.inl z.property.1⟩
  let wU : ↥(C ∪ {q}) := ⟨w.val, Or.inl w.property.1⟩
  let t := internalDepth G C q hs.2.2.2 zU
  have ht : 6 ≤ t := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  have hparent : internalDepth G C q hs.2.2.2
      (L.enumeration (parentIndex G B C q hs L z hp)).val = t - 1 := by
    simpa only [parentVertex] using
      (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hp).2.1
  have hsegment : ∀ i : Fin L.length, i ≤ parentIndex G B C q hs L z hp →
      internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤ t - 1 := by
    intro i hi
    exact (L.depth_monotone hi).trans (le_of_eq hparent)
  have hgap : ∀ i : Fin L.length,
      internalDepth G C q hs.2.2.2 (L.enumeration i).val + 2 ≤
        internalDepth G C q hs.2.2.2 wU →
      ¬ G.Adj (L.enumeration i).val.val w.val := by
    intro i hi hadj
    have hd := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
      (L.enumeration i).val wU hadj
    rw [Nat.dist_eq_sub_of_le (by omega)] at hd
    omega
  by_cases hpw : is_plain G B C q hs w
  · have horder := hearlier
    simp only [grading_earlier, gradingBlockCode, dite_eq_left hp, dite_eq_left hpw,
      Prod.lex_def, lt_self_iff_false, false_or, true_and] at horder
    rw [grading_stage_eq_depth_of_plain G B C q hs L z hp,
      grading_stage_eq_depth_of_plain G B C q hs L w hpw] at horder
    have hdepth : t ≤ internalDepth G C q hs.2.2.2 wU := by
      rcases horder with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact le_of_eq heq
    refine ⟨hdepth, ?_, ?_⟩
    · intro i hi
      rcases horder with hlt | ⟨_, hindex⟩
      · apply hgap i
        have hdi := hsegment i hi
        change t < internalDepth G C q hs.2.2.2 wU at hlt
        omega
      · intro hadj
        have hmin := ((parent_index_characterization G B C q hs L w hpw _).mp
          rfl).2 i hadj
        exact (not_le_of_gt (lt_of_le_of_lt hi hindex)) hmin
    · intro b hb hbw v hv
      apply hpw b hb hbw v
      change internalDepth G C q hs.2.2.2 v ≤ t - 3 at hv
      change internalDepth G C q hs.2.2.2 v ≤
        internalDepth G C q hs.2.2.2 wU - 3
      omega
  · have horder := hearlier
    simp only [grading_earlier, gradingBlockCode, dite_eq_left hp, dite_eq_right hpw,
      Prod.lex_def] at horder
    have hstage : gradingStage G B C q hs L z < gradingStage G B C q hs L w := by
      rcases horder with hlt | ⟨_, htag⟩
      · exact hlt
      · rcases htag with hlt | ⟨heq, _⟩ <;> omega
    rw [grading_stage_eq_depth_of_plain G B C q hs L z hp,
      grading_stage_eq_key_depth_add_three G B C q hs L w hpw] at hstage
    have hbound := grading_stage_le_depth G B C q hs L w
    rw [grading_stage_eq_key_depth_add_three G B C q hs L w hpw] at hbound
    change t < keyDepth G B C q hs L w hpw + 3 at hstage
    change keyDepth G B C q hs L w hpw + 3 ≤
      internalDepth G C q hs.2.2.2 wU at hbound
    have hdepth : t ≤ internalDepth G C q hs.2.2.2 wU := by omega
    refine ⟨hdepth, ?_, ?_⟩
    · intro i hi
      apply hgap i
      have hdi := hsegment i hi
      omega
    · intro b hb hbw v hv
      change internalDepth G C q hs.2.2.2 v ≤ t - 3 at hv
      have hvr : internalDepth G C q hs.2.2.2 v <
          keyDepth G B C q hs L w hpw := by omega
      have hkeydepth : keyDepth G B C q hs L w hpw =
          internalDepth G C q hs.2.2.2
            (L.enumeration (keyIndex G B C q hs L w hpw)).val :=
        (key_depth_characterization G B C q hs L w hpw _).mpr
          ⟨keyIndex G B C q hs L w hpw,
            (key_index_characterization G B C q hs L w hpw _).mp rfl, rfl⟩
      have hvmax : internalDepth G C q hs.2.2.2 v <
          maxInternalDepth G C q hs.2.2.2 := by
        rw [hkeydepth] at hvr
        exact hvr.trans (L.enumeration (keyIndex G B C q hs L w hpw)).property
      let j := L.enumeration.symm ⟨v, hvmax⟩
      have hj : (L.enumeration j).val = v :=
        congrArg Subtype.val (L.enumeration.apply_symm_apply ⟨v, hvmax⟩)
      have hjkey : j < keyIndex G B C q hs L w hpw :=
        GradingListing.index_lt_of_depth_lt G C q hs.2.2.2 L j _
          (by rw [hj, ← hkeydepth]; exact hvr)
      intro hbv
      apply key_minimality G B C q hs L w hpw j hjkey b hb hbw
      rw [hj]
      exact hbv.symm

end TPerfect.Internal
end
