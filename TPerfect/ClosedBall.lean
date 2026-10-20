module
public import Mathlib

@[expose] public section
namespace TPerfect
variable {V : Type*}

def closedBall [Fintype V] (G : SimpleGraph V) (v : V) (k : ℕ) : Set V :=
  {w | G.edist v w ≤ (k : ℕ∞)}

end TPerfect
end
