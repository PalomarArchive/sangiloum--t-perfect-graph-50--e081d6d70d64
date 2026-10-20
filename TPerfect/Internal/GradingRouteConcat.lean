module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! A generic induced-path concatenation step for the Routes proof. -/

public section

namespace TPerfect.Internal

open SimpleGraph

/-- Appending a fresh vertex whose only prefix neighbour is the endpoint preserves
both the path property and inducedness of the walk's subgraph. -/
theorem isPath_and_isInduced_concat_of_no_chord {V : Type*} {G : SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (hp : p.IsPath)
    (hinduced : p.toSubgraph.IsInduced) (hw : w ∉ p.support) (hvw : G.Adj v w)
    (hnoChord : ∀ x ∈ p.support, G.Adj x w → x = v) :
    (p.concat hvw).IsPath ∧ (p.concat hvw).toSubgraph.IsInduced := by
  refine ⟨hp.concat hw hvw, ?_⟩
  intro x hx y hy hxy
  have hx' : x ∈ p.support ∨ x = w := by
    simpa only [Walk.mem_verts_toSubgraph, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] using hx
  have hy' : y ∈ p.support ∨ y = w := by
    simpa only [Walk.mem_verts_toSubgraph, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] using hy
  rw [Walk.concat_eq_append, Walk.toSubgraph_append,
    Walk.toSubgraph_cons_nil_eq_subgraphOfAdj, Subgraph.sup_adj]
  rcases hx' with hx' | rfl
  · rcases hy' with hy' | rfl
    · exact Or.inl (hinduced (p.mem_verts_toSubgraph.mpr hx')
        (p.mem_verts_toSubgraph.mpr hy') hxy)
    · have hxv := hnoChord x hx' hxy
      subst x
      right
      simp only [subgraphOfAdj_adj]
  · rcases hy' with hy' | rfl
    · have hyv := hnoChord y hy' hxy.symm
      subst y
      right
      simp only [subgraphOfAdj_adj]
      exact Sym2.eq_swap
    · exact (G.irrefl hxy).elim

end TPerfect.Internal
