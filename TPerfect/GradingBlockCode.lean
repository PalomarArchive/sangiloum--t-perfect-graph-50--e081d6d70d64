module
public import TPerfect.GradingStage
public import TPerfect.ParentIndexCharacterization

@[expose] public section
namespace TPerfect

/-- Stage, keyed-before-plain tag, and selected index of a block. -/
noncomputable def gradingBlockCode {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : ℕ × (ℕ × Fin L.length) := by
  classical
  exact (gradingStage G B C q hs L z,
    if hp : is_plain G B C q hs z then
      (1, parentIndex G B C q hs L z hp)
    else (0, keyIndex G B C q hs L z hp))

end TPerfect
end
