module
public import TPerfect.KeyDepthCharacterization

@[expose] public section
namespace TPerfect

/-- The stage of a far vertex in the fixed grading. -/
noncomputable def gradingStage {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : ℕ := by
  classical
  exact if hp : is_plain G B C q hs z then
    internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩
  else keyDepth G B C q hs L z hp + 3

end TPerfect
end
