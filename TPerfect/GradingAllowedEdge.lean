module
public import TPerfect.GradingRouteParity

@[expose] public section
namespace TPerfect

/-- An edge of the far grading is allowed when its endpoints have the same fixed route parity. -/
def gradingAllowedEdge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Prop :=
  G.Adj u.val v.val ∧
    gradingRouteParity G B C q hs L W P u =
      gradingRouteParity G B C q hs L W P v

end TPerfect
end
