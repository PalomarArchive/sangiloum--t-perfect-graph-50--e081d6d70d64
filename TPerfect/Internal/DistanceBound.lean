module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! The adjacent-distance estimate from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Adjacent reachable vertices have ambient distances differing by at most one. -/
theorem dist_le_add_one_and_dist_le_add_one_of_adj {V : Type*}
    (G : SimpleGraph V) {v x y : V} (hx : G.Reachable v x)
    (hy : G.Reachable v y) (hxy : G.Adj x y) :
    G.dist v x ≤ G.dist v y + 1 ∧ G.dist v y ≤ G.dist v x + 1 := by
  constructor
  · simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm] using
      hy.dist_triangle_left x
  · simpa only [SimpleGraph.dist_eq_one_iff_adj.mpr hxy] using
      hx.dist_triangle_left y

end TPerfect.Internal
end
