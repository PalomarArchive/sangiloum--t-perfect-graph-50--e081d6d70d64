module

public import TPerfect.Internal.PositiveChainV2Assembly

/-! Joining the selected old path and the closing path into an induced cycle. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- Two induced paths with the same nonadjacent endpoints form an induced cycle
when they meet only at those endpoints and have no interior cross edge. -/
theorem closing_append_isCycle_and_isInduced {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (r : G.Walk v u)
    (hp : p.IsPath) (hr : r.IsPath)
    (hip : p.toSubgraph.IsInduced) (hir : r.toSubgraph.IsInduced)
    (hne : u ≠ v) (hna : ¬ G.Adj u v)
    (hinter : ∀ x ∈ p.support, x ∈ r.support → x = u ∨ x = v)
    (hcross : ∀ x ∈ p.support, x ≠ u → x ≠ v →
      ∀ y ∈ r.support, y ≠ u → y ≠ v → ¬ G.Adj x y) :
    (p.append r).IsCycle ∧ (p.append r).toSubgraph.IsInduced := by
  have hplen : 2 ≤ p.length := by
    by_contra! h
    have hz : p.length = 0 ∨ p.length = 1 := by omega
    rcases hz with hz | hz
    · exact hne (Walk.eq_of_length_eq_zero hz)
    · exact hna (Walk.adj_of_length_eq_one hz)
  have hrlen : 2 ≤ r.length := by
    by_contra! h
    have hz : r.length = 0 ∨ r.length = 1 := by omega
    rcases hz with hz | hz
    · exact hne (Walk.eq_of_length_eq_zero hz).symm
    · exact hna (Walk.adj_of_length_eq_one hz).symm
  have htail : (p.append r).tail.IsPath := by
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ huw t =>
      have hunot : u ∉ t.support := by
        have hn := hp.support_nodup
        exact (List.nodup_cons.mp hn).1
      have ht : t.IsPath := by
        simpa only [Walk.tail_cons, Walk.isPath_copy] using hp.tail
      have hmeet : ∀ x ∈ t.support, x ∈ r.support → x = v := by
        intro x hx hxr
        rcases hinter x (List.mem_cons_of_mem u hx) hxr with hxu | hxv
        · exact (hunot (hxu ▸ hx)).elim
        · exact hxv
      simpa only [Walk.cons_append, Walk.tail_cons, Walk.isPath_copy] using
        chain_v2_append_isPath t r ht hr hmeet
  refine ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨htail, by simp only [Walk.length_append]; omega⟩, ?_⟩
  rw [Walk.toSubgraph_append]
  intro x hx y hy hxy
  simp only [Subgraph.verts_sup, Set.mem_union, Walk.mem_verts_toSubgraph] at hx hy
  rw [Subgraph.sup_adj]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (hip (p.mem_verts_toSubgraph.mpr hx)
      (p.mem_verts_toSubgraph.mpr hy) hxy)
  · by_cases hxu : x = u
    · subst x
      exact Or.inr (hir r.end_mem_verts_toSubgraph (r.mem_verts_toSubgraph.mpr hy) hxy)
    · by_cases hxv : x = v
      · subst x
        exact Or.inr (hir r.start_mem_verts_toSubgraph (r.mem_verts_toSubgraph.mpr hy) hxy)
      · by_cases hyu : y = u
        · subst y
          exact Or.inl (hip (p.mem_verts_toSubgraph.mpr hx) p.start_mem_verts_toSubgraph hxy)
        · by_cases hyv : y = v
          · subst y
            exact Or.inl (hip (p.mem_verts_toSubgraph.mpr hx) p.end_mem_verts_toSubgraph hxy)
          · exact (hcross x hx hxu hxv y hy hyu hyv hxy).elim
  · by_cases hyu : y = u
    · subst y
      exact Or.inr (hir (r.mem_verts_toSubgraph.mpr hx) r.end_mem_verts_toSubgraph hxy)
    · by_cases hyv : y = v
      · subst y
        exact Or.inr (hir (r.mem_verts_toSubgraph.mpr hx) r.start_mem_verts_toSubgraph hxy)
      · by_cases hxu : x = u
        · subst x
          exact Or.inl (hip p.start_mem_verts_toSubgraph (p.mem_verts_toSubgraph.mpr hy) hxy)
        · by_cases hxv : x = v
          · subst x
            exact Or.inl (hip p.end_mem_verts_toSubgraph (p.mem_verts_toSubgraph.mpr hy) hxy)
          · exact (hcross y hy hyu hyv x hx hxu hxv hxy.symm).elim
  · exact Or.inr (hir (r.mem_verts_toSubgraph.mpr hx)
      (r.mem_verts_toSubgraph.mpr hy) hxy)

end TPerfect.Internal
end
