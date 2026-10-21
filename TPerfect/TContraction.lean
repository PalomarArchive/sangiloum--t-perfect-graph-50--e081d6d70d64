module
public import TPerfect.ClosedStarSetoid
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section
namespace TPerfect

/-- Contracts all edges at a vertex with stable open neighborhood. -/
def tContraction {V : Type*} [Finite V] (G : SimpleGraph V) (v : V)
    (_hstable : G.IsIndepSet (G.neighborSet v)) :
    SimpleGraph (Quotient (closedStarSetoid G v)) where
  Adj a b := a ≠ b ∧ ∃ x y : V,
    Quotient.mk (closedStarSetoid G v) x = a ∧
    Quotient.mk (closedStarSetoid G v) y = b ∧ G.Adj x y
  symm := ⟨by
    rintro a b ⟨hne, x, y, hx, hy, hxy⟩
    exact ⟨hne.symm, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end TPerfect
end
