module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The vertices of a cycle other than one selected vertex induce a connected graph. -/

public section
namespace TPerfect.Internal
open SimpleGraph

private theorem cycle_base_deletion_connected {V : Type*}
    (G : SimpleGraph V) {v : V} (C : G.Walk v v) (hc : C.IsCycle) :
    (G.induce {x | x ∈ C.support ∧ x ≠ v}).Connected := by
  classical
  cases C with
  | nil => exact (hc.not_nil Walk.Nil.nil).elim
  | @cons _ a _ ha p =>
    have hp : p.IsPath := (Walk.cons_isCycle_iff p ha).mp hc |>.1
    have hpn : ¬ p.Nil := Walk.not_nil_of_isCycle_cons hc
    have hb : G.Adj p.penultimate v := p.adj_penultimate hpn
    let P := p.dropLast
    have heq : p = P.concat hb := (Walk.concat_dropLast hb).symm
    have hnodup : (P.support.concat v).Nodup := by
      simpa only [heq, Walk.support_concat, List.concat_eq_append] using hp.support_nodup
    have hnot : v ∉ P.support := ((List.nodup_concat _ _).mp hnodup).1
    have hset : {x | x ∈ (p.cons ha).support ∧ x ≠ v} =
        {x | x ∈ P.support} := by
      ext x
      simp only [Set.mem_setOf_eq, Walk.support_cons, heq, Walk.support_concat,
        List.mem_cons, List.concat_eq_append, List.mem_append, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hx, hne⟩
        rcases hx with he | hx | he
        · exact (hne he).elim
        · exact hx
        · exact (hne he).elim
      · intro hx
        exact ⟨Or.inr (Or.inl hx), fun he => hnot (he ▸ hx)⟩
    rw [hset]
    exact P.connected_induce_support

/-- Deleting any one vertex from a cycle's vertex set leaves a connected induced graph. -/
theorem cycle_vertex_deletion_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a : V} (C : G.Walk a a) (hc : C.IsCycle)
    (v : V) (hv : v ∈ C.support) :
    (G.induce {x | x ∈ C.support ∧ x ≠ v}).Connected := by
  classical
  have h := cycle_base_deletion_connected G (C.rotate v hv) (hc.rotate hv)
  have he : {x | x ∈ (C.rotate v hv).support ∧ x ≠ v} =
      {x | x ∈ C.support ∧ x ≠ v} := by
    ext x
    exact and_congr (Walk.mem_support_rotate_iff C v hv) Iff.rfl
  rw [he] at h
  exact h

end TPerfect.Internal
end
