module

public import TPerfect.GradingAllowedEdge
public import TPerfect.Potential

/-! The allowed edge for closing, from the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Potential at least three forces an edge whose fixed route parities agree. -/
theorem closing_allowed_edge {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (hpotential : (3 : ℕ∞) ≤ potential G C q) :
    ∃ u v : {z : V // z ∈ C ∧ 5 < G.edist q z},
      gradingAllowedEdge G B C q hs L W P u v := by
  classical
  by_contra hnone
  let F := C \ closedBall G q 5
  let far (z : F) : {z : V // z ∈ C ∧ 5 < G.edist q z} :=
    ⟨z.val, z.property.1, lt_of_not_ge z.property.2⟩
  let color (z : F) := gradingRouteParity G B C q hs L W P (far z)
  have hvalid : ∀ {x y : F}, (G.induce F).Adj x y → color x ≠ color y := by
    intro x y hxy heq
    exact hnone ⟨far x, far y, hxy, heq⟩
  have hcolor : (G.induce F).Colorable 2 :=
    ⟨SimpleGraph.Coloring.mk color hvalid⟩
  have hle : potential G C q ≤ (2 : ℕ∞) := hcolor.chromaticNumber_le
  have hbad := hpotential.trans hle
  norm_num at hbad

end TPerfect.Internal
end
