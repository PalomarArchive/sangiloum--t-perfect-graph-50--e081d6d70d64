module

public import TPerfect.ObservationBall
import TPerfect.Internal.BallColouring

/-! Applying the Ball lemma under the odd-girth hypothesis, from
the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Odd girth supplies the two stability premises of the Ball lemma. -/
theorem chromaticNumber_le_max_two_and_sub_one_le_of_oddGirthAtLeast
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (C : Set V) (q : V)
    (hodd : OddGirthAtLeast G (2 * k + 3)) :
    (G.induce C).chromaticNumber ≤
        max 2 ((G.induce (C \ closedBall G q k)).chromaticNumber + 1) ∧
      (3 ≤ (G.induce C).chromaticNumber →
        (G.induce C).chromaticNumber - 1 ≤
          (G.induce (C \ closedBall G q k)).chromaticNumber) := by
  obtain ⟨heven, hoddClass, _⟩ :=
    TPerfect.ball_parity_indep_and_chromatic_le_two G k q hodd
  exact chromaticNumber_le_max_two_and_sub_one_le_of_ball_parity_indep
    G k C q heven hoddClass

end TPerfect.Internal
end
