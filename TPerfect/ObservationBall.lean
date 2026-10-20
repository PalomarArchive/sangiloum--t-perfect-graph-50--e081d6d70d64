module
public import Mathlib
public import TPerfect.OddGirthAtLeast
public import TPerfect.ClosedBall
import TPerfect.Internal.ObservationBall

public section
namespace TPerfect
variable {V : Type*}

theorem ball_parity_indep_and_chromatic_le_two [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (v : V)
    (hodd : OddGirthAtLeast G (2 * k + 3)) :
    G.IsIndepSet
        {w | w ∈ closedBall G v k ∧ Even (G.dist v w)} ∧
    G.IsIndepSet
        {w | w ∈ closedBall G v k ∧ Odd (G.dist v w)} ∧
    (G.induce (closedBall G v k)).chromaticNumber ≤ 2 :=
by exact TPerfect.Internal.ball_parity_indep_and_chromatic_le_two G k v hodd

end TPerfect
end
