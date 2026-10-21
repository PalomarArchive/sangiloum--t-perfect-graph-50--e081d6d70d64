/- Copyright (c) 2026. All rights reserved. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Distance levels in a connected component are ambient spheres,
from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Passing to a connected component preserves extended graph distance. -/
theorem core_component_edist_eq {V : Type*} (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v x : C) :
    C.toSimpleGraph.edist v x = G.edist v.val x.val := by
  classical
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (C.reachable_of_mem_supp v.property x.property).exists_walk_length_eq_edist
    have hs : ∀ y ∈ p.support, y ∈ C.supp := by
      intro y hy
      rw [C.mem_supp_iff y]
      exact (SimpleGraph.ConnectedComponent.sound (p.takeUntil y hy).reachable).symm.trans
        v.property
    have hlen : (p.induce C.supp hs).length = p.length := by
      exact (SimpleGraph.Walk.length_map _ _).symm.trans
        (congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.map_induce p hs))
    calc
      C.toSimpleGraph.edist v x ≤ ((p.induce C.supp hs).length : ℕ∞) :=
        SimpleGraph.edist_le (p.induce C.supp hs)
      _ = G.edist v.val x.val := by rw [hlen, hp]
  · obtain ⟨p, hp⟩ := (C.connected_toSimpleGraph v x).exists_walk_length_eq_edist
    calc
      G.edist v.val x.val ≤ ((p.map C.toSimpleGraph_hom).length : ℕ∞) :=
        SimpleGraph.edist_le (p.map C.toSimpleGraph_hom)
      _ = C.toSimpleGraph.edist v x := by rw [SimpleGraph.Walk.length_map, hp]

/-- Every component distance level, viewed in the ambient vertex set, is the
ambient extended-distance sphere of the same radius. -/
theorem core_component_level_image_eq_edist_sphere
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v : C) (t : ℕ) :
    Subtype.val '' {x : C | C.toSimpleGraph.dist v x = t} =
      {x : V | G.edist v.val x = (t : ℕ∞)} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change G.edist v.val y.val = (t : ℕ∞)
    rw [← core_component_edist_eq G C v y,
      ← (C.connected_toSimpleGraph v y).coe_dist_eq_edist, hy]
  · intro hx
    have hr : G.Reachable v.val x :=
      SimpleGraph.reachable_of_edist_ne_top (by rw [hx]; exact ENat.natCast_ne_top t)
    have hxC : x ∈ C.supp := by
      rw [C.mem_supp_iff x]
      exact (SimpleGraph.ConnectedComponent.sound hr).symm.trans v.property
    refine ⟨⟨x, hxC⟩, ?_, rfl⟩
    change C.toSimpleGraph.dist v ⟨x, hxC⟩ = t
    apply ENat.natCast_inj.mp
    rw [(C.connected_toSimpleGraph v ⟨x, hxC⟩).coe_dist_eq_edist,
      core_component_edist_eq G C v ⟨x, hxC⟩]
    exact hx

end TPerfect.Internal
end
