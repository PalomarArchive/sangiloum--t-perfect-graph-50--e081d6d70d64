module
public import TPerfect.SameGradingBlock
import TPerfect.Internal.SameGradingBlockCharacterization

public section
namespace TPerfect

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
        parentIndex G B C q hs L z hz = parentIndex G B C q hs L w hw) :=
by exact TPerfect.Internal.same_grading_block_iff G B C q hs L z w

end TPerfect
end
