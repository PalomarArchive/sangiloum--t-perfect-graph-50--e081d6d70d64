/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingEarlier
public import TPerfect.KeyDepth
import TPerfect.Internal.GradingStageFacts
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingFarLevels
import Mathlib.Tactic

/-! The keyed case of Later vertices, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Every vertex in a block later than a keyed vertex avoids its initial key segment,
both directly and through its covering neighbours. -/
theorem grading_later_keyed {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    (hk : is_keyed G B C q hs z) →
      ∀ w : {w : V // w ∈ C ∧ 5 < G.edist q w},
        grading_earlier G B C q hs L z w →
        keyDepth G B C q hs L z hk + 3 ≤
          internalDepth G C q hs.2.2.2 ⟨w.val, Or.inl w.property.1⟩ ∧
        (∀ i : Fin L.length, i ≤ keyIndex G B C q hs L z hk →
          ¬ G.Adj (L.enumeration i).val.val w.val) ∧
        (∀ b ∈ B, G.Adj b w.val → ∀ i : Fin L.length,
          i ≤ keyIndex G B C q hs L z hk →
          ¬ G.Adj b (L.enumeration i).val.val) := by
  classical
  intro hk w he
  have hstage : gradingStage G B C q hs L z ≤ gradingStage G B C q hs L w := by
    have horder := he
    rw [grading_earlier, Prod.lex_def] at horder
    exact horder.elim le_of_lt (fun h => le_of_eq h.1)
  have hdepth : keyDepth G B C q hs L z hk + 3 ≤
      internalDepth G C q hs.2.2.2 ⟨w.val, Or.inl w.property.1⟩ := by
    rw [grading_stage_eq_key_depth_add_three G B C q hs L z hk] at hstage
    exact hstage.trans (grading_stage_le_depth G B C q hs L w)
  have hkey : keyDepth G B C q hs L z hk =
      internalDepth G C q hs.2.2.2
        (L.enumeration (keyIndex G B C q hs L z hk)).val :=
    (key_depth_characterization G B C q hs L z hk _).mpr
      ⟨keyIndex G B C q hs L z hk,
        (key_index_characterization G B C q hs L z hk _).mp rfl, rfl⟩
  have hinitial (i : Fin L.length) (hi : i ≤ keyIndex G B C q hs L z hk) :
      internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤
        keyDepth G B C q hs L z hk := by
    rw [hkey]
    exact L.depth_monotone hi
  refine ⟨hdepth, ?_, ?_⟩
  · intro i hi hadj
    have hlow := hinitial i hi
    have hdiff := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
      (L.enumeration i).val ⟨w.val, Or.inl w.property.1⟩ hadj
    rw [Nat.dist_eq_sub_of_le (by omega)] at hdiff
    omega
  · intro b hb hbw i hi
    by_cases hpw : is_plain G B C q hs w
    · exact hpw b hb hbw (L.enumeration i).val (by
        have hlow := hinitial i hi
        omega)
    · have hkw : is_keyed G B C q hs w := hpw
      have horder := he
      simp only [grading_earlier, gradingBlockCode, dite_eq_right hk, dite_eq_right hkw,
        Prod.lex_def, lt_self_iff_false, false_or, true_and] at horder
      have hindex : keyIndex G B C q hs L z hk < keyIndex G B C q hs L w hkw := by
        rcases horder with hlt | ⟨_, hlt⟩
        · by_contra hn
          have hreverse := grading_stage_le_of_key_index_le G B C q hs L w z hkw hk
            (le_of_not_gt hn)
          omega
        · exact hlt
      intro hadj
      exact key_minimality G B C q hs L w hkw i (lt_of_le_of_lt hi hindex)
        b hb hbw hadj.symm

end TPerfect.Internal
end
