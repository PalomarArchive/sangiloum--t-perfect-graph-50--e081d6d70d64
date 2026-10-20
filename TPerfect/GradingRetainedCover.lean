/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingBZero
public import TPerfect.KeyIndex

@[expose] public section
namespace TPerfect

/-- The retained cover B_z, using the fixed grading listing. -/
noncomputable def gradingRetainedCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Set V := by
  classical
  exact if hp : is_plain G B C q hs z then
    {b | b ∈ B ∧ ∀ v : ↥(C ∪ {q}),
      internalDepth G C q hs.2.2.2 v ≤
        internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 3 →
      ¬ G.Adj b v.val}
  else
    {b | b ∈ B ∧ ∀ i : Fin L.length,
      i ≤ keyIndex G B C q hs L z hp →
      ¬ G.Adj b (L.enumeration i).val.val}

end TPerfect
end
