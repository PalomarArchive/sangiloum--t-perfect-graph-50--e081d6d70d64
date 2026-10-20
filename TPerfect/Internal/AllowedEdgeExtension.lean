module
public import TPerfect.Internal.AllowedEdgeExtensionConstruction

/-! Exact provider for the source's Allowed edge lemma. -/

public section
namespace TPerfect.Internal

/-- The complete source Allowed edge extension, using the audited ordinary construction. -/
theorem allowed_edge_extension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hallowed : gradingAllowedEdge G B C q hs L W P u v)
    (U : Set V)
    (hUfar : ∀ z ∈ U, z ∈ C ∧ 5 < G.edist q z)
    (hUne : U.Nonempty)
    (hUconn : (G.induce U).Connected)
    (hUlater : ∀ (z : V) (hz : z ∈ U),
      grading_earlier G B C q hs L u ⟨z, hUfar z hz⟩ ∧
      grading_earlier G B C q hs L v ⟨z, hUfar z hz⟩)
    (hvU : ∃ z ∈ U, G.Adj v.val z)
    (huU : ∀ z ∈ U, ¬ G.Adj u.val z) :
    ∃ (B' : Set V) (paths : Finset (G.Walk q v.val)),
      is_extension G B C q B' U v.val paths ∧
      paths.card = 2 ∧
      (∃ Q₁ ∈ paths, Odd Q₁.length) ∧
      (∃ Q₂ ∈ paths, Even Q₂.length) := by
  exact allowed_edge_extension_construction G B C q hs L W P u v hallowed U hUfar
    hUne hUconn hUlater hvU huU

end TPerfect.Internal
end
