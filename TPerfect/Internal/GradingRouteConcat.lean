module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! A generic induced-path concatenation step for the Routes proof. -/

public section

namespace TPerfect.Internal

open SimpleGraph

/-- Membership in the support after appending one edge. -/
theorem mem_support_concat_iff {V : Type*} {G : SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) (x : V) :
    x ∈ (p.concat h).support ↔ x ∈ p.support ∨ x = w := by
  have hs := congrArg (List.Mem x) (Walk.support_concat p h)
  constructor
  · intro hx
    rcases List.mem_append.mp (hs.mp hx) with ha | hb
    · exact Or.inl ha
    · exact Or.inr (List.mem_singleton.mp hb)
  · intro hx
    apply hs.mpr
    apply List.mem_append.mpr
    rcases hx with ha | hb
    · exact Or.inl ha
    · exact Or.inr (List.mem_singleton.mpr hb)

/-- Appending an edge preserves vertices through the end of the original walk. -/
theorem getVert_concat_of_le {V : Type*} {G : SimpleGraph V}
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) (i : ℕ)
    (hi : i ≤ p.length) :
    (p.concat h).getVert i = p.getVert i := by
  rw [Walk.concat_eq_append]
  exact (Walk.getVert_append' p (Walk.cons h Walk.nil) i).trans (ite_eq_left hi)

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
