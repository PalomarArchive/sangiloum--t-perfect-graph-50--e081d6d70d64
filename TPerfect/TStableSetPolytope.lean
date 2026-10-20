module
public import Mathlib

@[expose] public section
namespace TPerfect
variable {V : Type*}

noncomputable def tStableSetPolytope [Fintype V]
    (G : SimpleGraph V) : Set (V → ℝ) := by
  classical
  exact {x | (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
    (∀ u v, G.Adj u v → x u + x v ≤ 1) ∧
    (∀ v (c : G.Walk v v), c.IsCycle → Odd c.length →
      (∑ w ∈ c.support.toFinset, x w) ≤
        ((c.length : ℝ) - 1) / 2)}

end TPerfect
end
