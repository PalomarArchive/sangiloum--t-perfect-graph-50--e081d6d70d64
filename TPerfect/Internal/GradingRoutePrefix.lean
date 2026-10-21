/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.InternalDepth
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Combinatorics.SimpleGraph.Metric
import Lean.Elab.Tactic.Omega

/-! Shortest internal prefixes used in the Routes proof (the source manuscript).
These facts apply to every shortest walk in `G[C ∪ {q}]`. -/

public section

namespace TPerfect.Internal

open SimpleGraph

/-- Mapping a shortest internal prefix to the ambient graph preserves its path property. -/
theorem grading_shortest_prefix_isPath {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected) (v : ↥(C ∪ {q}))
    (p : (G.induce (C ∪ {q})).Walk ⟨q, Or.inr (Set.mem_singleton q)⟩ v)
    (hp : p.length = internalDepth G C q hconn v) :
    (p.map (Embedding.induce (C ∪ {q})).toHom).IsPath :=
  Walk.IsPath.map (p := p) Subtype.val_injective (p.isPath_of_length_eq_dist hp)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (C : Set V) (q : V)
  (hconn : (G.induce (C ∪ {q})).Connected) (v : ↥(C ∪ {q}))
  (p : (G.induce (C ∪ {q})).Walk ⟨q, Or.inr (Set.mem_singleton q)⟩ v)
  (hp : p.length = internalDepth G C q hconn v)

include hp

/-- A shortest internal prefix visits position `i` at internal depth `i`. -/
theorem grading_shortest_prefix_depth (i : ℕ) (hi : i ≤ p.length) :
    internalDepth G C q hconn (p.getVert i) = i := by
  have h := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, Nat.min_eq_left hi] at h
  exact h.symm

/-- Any edge between two positions of a shortest prefix joins consecutive positions. -/
theorem grading_shortest_prefix_adjacent_positions (i j : ℕ)
    (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hadj : G.Adj (p.getVert i).val (p.getVert j).val) :
    i + 1 = j ∨ j + 1 = i := by
  have hadj' : (G.induce (C ∪ {q})).Adj (p.getVert i) (p.getVert j) := hadj
  have hdiff := hadj'.diff_dist_adj (u := ⟨q, Or.inr (Set.mem_singleton q)⟩)
  change internalDepth G C q hconn (p.getVert j) =
      internalDepth G C q hconn (p.getVert i) ∨
    internalDepth G C q hconn (p.getVert j) =
      internalDepth G C q hconn (p.getVert i) + 1 ∨
    internalDepth G C q hconn (p.getVert j) =
      internalDepth G C q hconn (p.getVert i) - 1 at hdiff
  rw [grading_shortest_prefix_depth G C q hconn v p hp i hi,
    grading_shortest_prefix_depth G C q hconn v p hp j hj] at hdiff
  have hne : i ≠ j := by
    intro hij
    subst j
    exact G.irrefl hadj
  omega

/-- The subgraph traversed by a shortest internal prefix is induced in the ambient graph. -/
theorem grading_shortest_prefix_isInduced :
    (p.map (Embedding.induce (C ∪ {q})).toHom).toSubgraph.IsInduced := by
  let p' := p.map (Embedding.induce (C ∪ {q})).toHom
  intro x hx y hy hxy
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
    (p'.mem_verts_toSubgraph.mp hx)
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
    (p'.mem_verts_toSubgraph.mp hy)
  have hlen : p'.length = p.length := Walk.length_map _ _
  have hadj : G.Adj (p.getVert i).val (p.getVert j).val := by
    have hi : p'.getVert i = (p.getVert i).val := by
      change (p.map (Embedding.induce (C ∪ {q})).toHom).getVert i = _
      rw [Walk.getVert_map]
      simp [Embedding.induce, Embedding.comap_apply]
    have hj : p'.getVert j = (p.getVert j).val := by
      change (p.map (Embedding.induce (C ∪ {q})).toHom).getVert j = _
      rw [Walk.getVert_map]
      simp [Embedding.induce, Embedding.comap_apply]
    rw [hi, hj] at hxy
    exact hxy
  obtain hij | hji := grading_shortest_prefix_adjacent_positions G C q hconn v p hp
    i j (hlen ▸ hi) (hlen ▸ hj) hadj
  · rw [← hij]
    exact p'.toSubgraph_adj_getVert (by omega)
  · rw [← hji]
    exact (p'.toSubgraph_adj_getVert (by omega)).symm

/-- Every ambient support vertex of a shortest internal prefix has depth at most its end. -/
theorem grading_shortest_prefix_support_depth_le (x : ↥(C ∪ {q}))
    (hx : x.val ∈ (p.map (Embedding.induce (C ∪ {q})).toHom).support) :
    internalDepth G C q hconn x ≤ internalDepth G C q hconn v := by
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have heq : y = x := Subtype.ext hyx
  subst y
  obtain ⟨i, hi, hilen⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  rw [← hi, grading_shortest_prefix_depth G C q hconn v p hp i hilen]
  exact hp ▸ hilen

end TPerfect.Internal
