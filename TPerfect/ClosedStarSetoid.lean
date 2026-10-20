module
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section
namespace TPerfect

/-- Identifies precisely the closed neighborhood of `v`. -/
def closedStarSetoid {V : Type*} (G : SimpleGraph V) (v : V) : Setoid V where
  r x y := x = y ∨ ((x = v ∨ G.Adj v x) ∧ (y = v ∨ G.Adj v y))
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro x y h
    exact h.elim (fun he => Or.inl he.symm) (fun hp => Or.inr hp.symm), by
    intro x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    exact Or.inr ⟨hxy.1, hyz.2⟩⟩

end TPerfect
end
