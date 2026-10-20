module
public import Mathlib

@[expose] public section
namespace TPerfect
variable {V : Type*}

noncomputable def stableSetPolytope [Fintype V]
    (G : SimpleGraph V) : Set (V → ℝ) := by
  classical
  exact convexHull ℝ
    {x | ∃ s : Set V, G.IsIndepSet s ∧
      ∀ v, x v = if v ∈ s then 1 else 0}

end TPerfect
end
