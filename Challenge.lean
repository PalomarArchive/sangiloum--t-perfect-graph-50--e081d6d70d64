module
public import Mathlib

public section

/-!
# The 50-color theorem for t-perfect graphs

For a finite graph, the stable set polytope is the convex hull of incidence
vectors of its independent vertex sets. The t-stable set polytope is specified
by nonnegativity and upper bounds on coordinates, edge inequalities, and
odd-cycle inequalities. A graph is t-perfect when these two polytopes agree.
The four-color question attributed to Bruce Shepherd remains open. Earlier
work bounded the chromatic number by 199053, then by 186; the present theorem
improves that bound to 50 without asserting four-colorability.
-/

namespace TPerfect.Palomar

variable {V : Type*}

/-- Every finite t-perfect graph admits a proper coloring with at most 50 colors.
The hypothesis spells out the polytope equality so that this statement has no
project-specific imports or opaque project-defined predicates. -/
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
  sorry

end TPerfect.Palomar
end
