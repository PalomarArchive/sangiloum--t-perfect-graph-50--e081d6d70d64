module
public import Mathlib
import TPerfect.Internal.TheoremA

public section
namespace TPerfect.Palomar

variable {V : Type*}

/-- The 50-color theorem, proved by the project development. -/
theorem fiftyColor [Fintype V] (G : SimpleGraph V)
    (ht :
      (show Set (V → ℝ) from by
        classical
        exact convexHull ℝ
          {x : V → ℝ | ∃ s : Set V, G.IsIndepSet s ∧
            ∀ v, x v = if v ∈ s then 1 else 0}) =
      (show Set (V → ℝ) from by
        classical
        exact {x : V → ℝ | (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
          (∀ u v, G.Adj u v → x u + x v ≤ 1) ∧
          (∀ v (c : G.Walk v v), c.IsCycle → Odd c.length →
            (∑ w ∈ c.support.toFinset, x w) ≤
              ((c.length : ℝ) - 1) / 2)})) :
    G.Colorable 50 := by
  change TPerfect.IsTPerfect G at ht
  exact TPerfect.Internal.theoremA G ht

end TPerfect.Palomar
end
