module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Actual induced walk transport through graph embeddings and induced carriers. -/
public section
namespace TPerfect.Internal
open SimpleGraph

theorem subgraph_map_isInduced {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (S : G.Subgraph) (hs : S.IsInduced) :
    (S.map e.toHom).IsInduced := by
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hab
  exact ⟨a, b, hs ha hb (e.map_adj_iff.mp hab), rfl, rfl⟩

theorem walk_map_isInduced {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) {a b : V} (p : G.Walk a b) (hi : p.toSubgraph.IsInduced) :
    (p.map e.toHom).toSubgraph.IsInduced := by
  rw [Walk.toSubgraph_map]
  exact subgraph_map_isInduced e p.toSubgraph hi

set_option backward.isDefEq.respectTransparency.types false in
theorem walk_induce_isInduced {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (S : Set V) (hs : ∀ x ∈ p.support, x ∈ S)
    (hi : p.toSubgraph.IsInduced) : (p.induce S hs).toSubgraph.IsInduced := by
  intro x hx y hy hxy
  let Q := p.induce S hs
  let e : G.induce S ↪g G := Embedding.induce S
  have hto : Q.toSubgraph.map e.toHom = p.toSubgraph := by
    calc
      Q.toSubgraph.map e.toHom = (Q.map e.toHom).toSubgraph :=
        (Walk.toSubgraph_map e.toHom Q).symm
      _ = p.toSubgraph := congrArg Walk.toSubgraph (Walk.map_induce p hs)
  have hx' : x.val ∈ p.toSubgraph.verts := by
    rw [← hto, Subgraph.map_verts]
    exact ⟨x, hx, rfl⟩
  have hy' : y.val ∈ p.toSubgraph.verts := by
    rw [← hto, Subgraph.map_verts]
    exact ⟨y, hy, rfl⟩
  have hh := hi hx' hy' hxy
  rw [← hto, Subgraph.map_adj] at hh
  obtain ⟨v,w,hvw,hv,hw⟩ := hh
  have hv' : v = x := Subtype.ext hv
  have hw' : w = y := Subtype.ext hw
  exact hv' ▸ hw' ▸ hvw

end TPerfect.Internal
end
