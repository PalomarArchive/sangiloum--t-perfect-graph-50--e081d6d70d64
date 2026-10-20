module
public import TPerfect.SameGradingBlock

public section
namespace TPerfect.Internal

/-- The complete plain/keyed block equivalence from the source. -/
theorem same_grading_block_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z w : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    same_grading_block G B C q hs L z w ↔
      (∃ (hz : is_keyed G B C q hs z) (hw : is_keyed G B C q hs w),
        keyIndex G B C q hs L z hz = keyIndex G B C q hs L w hw) ∨
      (∃ (hz : is_plain G B C q hs z) (hw : is_plain G B C q hs w),
        internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ =
          internalDepth G C q hs.2.2.2 ⟨w.val, Or.inl w.property.1⟩ ∧
        parentIndex G B C q hs L z hz = parentIndex G B C q hs L w hw) := by
  classical
  by_cases hz : is_plain G B C q hs z
  · by_cases hw : is_plain G B C q hs w
    · simp only [same_grading_block, gradingBlockCode, gradingStage, Prod.mk.injEq, true_and,
        is_keyed, hz, hw, dite_true, not_true_eq_false,
        IsEmpty.exists_iff, false_or, exists_true_left]
    · simp only [same_grading_block, gradingBlockCode, gradingStage, Prod.mk.injEq, one_ne_zero,
        false_and, and_false, is_keyed,
        hz, hw, dite_true, dite_false, not_true_eq_false, not_false_eq_true, exists_false,
        IsEmpty.exists_iff, false_or]
  · by_cases hw : is_plain G B C q hs w
    · simp only [same_grading_block, gradingBlockCode, gradingStage, Prod.mk.injEq,
        Nat.zero_ne_one, false_and, and_false, is_keyed,
        hz, hw, dite_true, dite_false, not_true_eq_false, not_false_eq_true, exists_false,
        IsEmpty.exists_iff, false_or]
    · simp only [same_grading_block, gradingBlockCode, gradingStage, Prod.mk.injEq, true_and,
        is_keyed, hz, hw, dite_false,
        not_false_eq_true, exists_true_left, IsEmpty.exists_iff, or_false]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by simp only [keyDepth, keyVertex, h], h⟩

end TPerfect.Internal
end
