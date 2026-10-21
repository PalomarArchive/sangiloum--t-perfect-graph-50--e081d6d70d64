/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingStage
import TPerfect.GradingRoutes
import TPerfect.Internal.GradingParentKeyFacts
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingKeyWitnessFamilyExistence
import TPerfect.Internal.GradingRoutePrefixChoices
import Mathlib.Tactic

/-! Stage formulas, bounds and keyed monotonicity from the source manuscript. -/

public section
namespace TPerfect.Internal

variable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})

/-- A plain vertex has its actual internal depth as its stage. -/
theorem grading_stage_eq_depth_of_plain (hp : is_plain G B C q hs z) :
    gradingStage G B C q hs L z =
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ := by
  classical
  simp only [gradingStage, dite_eq_left hp]

/-- A keyed vertex has stage equal to its key depth plus three. -/
theorem grading_stage_eq_key_depth_add_three (hk : is_keyed G B C q hs z) :
    gradingStage G B C q hs L z = keyDepth G B C q hs L z hk + 3 := by
  classical
  simp only [gradingStage, dite_eq_right hk]

/-- The lower key-depth bound in the sealed Routes theorem gives stage at least seven. -/
theorem grading_stage_ge_seven_of_keyed (hk : is_keyed G B C q hs z) :
    7 ≤ gradingStage G B C q hs L z := by
  obtain ⟨W⟩ := TPerfect.nonempty_grading_key_witnesses G B C q hs L
  obtain ⟨P⟩ := nonempty_grading_route_prefixes G B C q hs L
  have hfour := ((grading_routes G B C q hs L W P z).2.2.2 hk).2.2.2.2
  rw [grading_stage_eq_key_depth_add_three G B C q hs L z hk]
  omega

/-- Every far vertex has internal depth at least its stage. -/
theorem grading_stage_le_depth :
    gradingStage G B C q hs L z ≤
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ := by
  classical
  by_cases hp : is_plain G B C q hs z
  · rw [grading_stage_eq_depth_of_plain G B C q hs L z hp]
  · rw [grading_stage_eq_key_depth_add_three G B C q hs L z hp]
    have hkey := key_depth_le G B C q hs L z hp
    have hsix := grading_far_internal_depth_ge_six G C q hs.2.2.2
      ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
    change 6 ≤ internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ at hsix
    omega

/-- For the fixed listing, the stages of keyed vertices are nondecreasing in key index. -/
theorem grading_stage_le_of_key_index_le
    (w : {w : V // w ∈ C ∧ 5 < G.edist q w})
    (hkz : is_keyed G B C q hs z) (hkw : is_keyed G B C q hs w)
    (hindex : keyIndex G B C q hs L z hkz ≤ keyIndex G B C q hs L w hkw) :
    gradingStage G B C q hs L z ≤ gradingStage G B C q hs L w := by
  have hz : keyDepth G B C q hs L z hkz =
      internalDepth G C q hs.2.2.2
        (L.enumeration (keyIndex G B C q hs L z hkz)).val :=
    (key_depth_characterization G B C q hs L z hkz _).mpr
      ⟨keyIndex G B C q hs L z hkz,
        (key_index_characterization G B C q hs L z hkz _).mp rfl, rfl⟩
  have hw : keyDepth G B C q hs L w hkw =
      internalDepth G C q hs.2.2.2
        (L.enumeration (keyIndex G B C q hs L w hkw)).val :=
    (key_depth_characterization G B C q hs L w hkw _).mpr
      ⟨keyIndex G B C q hs L w hkw,
        (key_index_characterization G B C q hs L w hkw _).mp rfl, rfl⟩
  rw [grading_stage_eq_key_depth_add_three G B C q hs L z hkz,
    grading_stage_eq_key_depth_add_three G B C q hs L w hkw, hz, hw]
  exact Nat.add_le_add_right (L.depth_monotone hindex) 3

end TPerfect.Internal
end
