module
public import Mathlib.Order.Prod.Lex.Basic
public import TPerfect.SameGradingBlock

@[expose] public section
namespace TPerfect

/-- Strict precedence of the blocks of two far vertices. -/
def grading_earlier {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z w : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
    (gradingBlockCode G B C q hs L z) (gradingBlockCode G B C q hs L w)

end TPerfect
end
