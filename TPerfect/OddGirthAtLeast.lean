module
public import Mathlib

@[expose] public section
namespace TPerfect
variable {V : Type*}

def OddGirthAtLeast [Fintype V] (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → Odd c.length → n ≤ c.length

end TPerfect
end
