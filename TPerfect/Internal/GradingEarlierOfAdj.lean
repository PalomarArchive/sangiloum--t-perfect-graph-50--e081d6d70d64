module
public import TPerfect.GradingEarlier
public import TPerfect.GradingBlocks

/-! Comparability of adjacent far vertices, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- The endpoints of every far edge have strictly ordered grading blocks. -/
theorem grading_earlier_or_earlier_of_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (huv : G.Adj u.val v.val) :
    grading_earlier G B C q hs L u v ∨ grading_earlier G B C q hs L v u := by
  have hne : gradingBlockCode G B C q hs L u ≠ gradingBlockCode G B C q hs L v := by
    intro heq
    exact (grading_blocks G B C q hs L W u v heq).1 huv
  obtain hlt | heq | hgt := trichotomous_of
    (Prod.Lex (fun a b : ℕ => a < b)
      (Prod.Lex (fun a b : ℕ => a < b) (fun a b : Fin L.length => a < b)))
    (gradingBlockCode G B C q hs L u) (gradingBlockCode G B C q hs L v)
  · exact Or.inl hlt
  · exact False.elim (hne heq)
  · exact Or.inr hgt

end TPerfect.Internal
