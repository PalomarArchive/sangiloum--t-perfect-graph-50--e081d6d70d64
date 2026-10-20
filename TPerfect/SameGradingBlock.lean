module
public import TPerfect.GradingBlockCode

@[expose] public section
namespace TPerfect

/-- Two far vertices lie in the same block of the fixed grading. -/
def same_grading_block {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z w : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Prop :=
  gradingBlockCode G B C q hs L z = gradingBlockCode G B C q hs L w

end TPerfect
end
