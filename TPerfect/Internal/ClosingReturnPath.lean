/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.RopeSetting
import TPerfect.Internal.GradingRoutePrefix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walks.Subwalks

/-! The return path through lower levels in the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

private theorem previous_level_neighbor {V : Type*}
    (G : SimpleGraph V) (X : Set V) (o v : X)
    (hconn : (G.induce X).Connected) (s : ℕ) (hs : 0 < s)
    (hv : (G.induce X).dist o v = s) :
    ∃ a : X, (G.induce X).dist o a = s - 1 ∧ G.Adj v.val a.val := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v o
  rw [dist_comm, hv] at hp
  cases p with
  | nil => simp only [Walk.length_nil] at hp; omega
  | @cons _ a _ hva p =>
    refine ⟨a, ?_, hva⟩
    have hl : (G.induce X).dist o a ≤ p.length := by
      simpa only [dist_comm] using (G.induce X).dist_le p
    have hu := Adj.diff_dist_adj (u := o) hva
    simp only [Walk.length_cons] at hp
    omega

private theorem connected_lower_levels_with_pair {V : Type*}
    (G : SimpleGraph V) (X : Set V) (o a1 a2 : X)
    (hconn : (G.induce X).Connected) (k : ℕ)
    (ha1 : (G.induce X).dist o a1 = k + 1)
    (ha2 : (G.induce X).dist o a2 = k + 1) :
    (G.induce ({a1.val, a2.val} ∪
      Subtype.val '' {x : X | (G.induce X).dist o x ≤ k})).Connected := by
  let U : Set V := {a1.val, a2.val} ∪
    Subtype.val '' {x : X | (G.induce X).dist o x ≤ k}
  have ho : o.val ∈ U :=
    Or.inr ⟨o, by simp only [Set.mem_setOf_eq, dist_self]; omega, rfl⟩
  have hr : ∀ z : U, (G.induce U).Reachable ⟨o.val, ho⟩ z := by
    intro z
    have hzX : z.val ∈ X := by
      rcases z.property with hp | ⟨x, _, heq⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with h | h
        · exact h ▸ a1.property
        · exact h ▸ a2.property
      · exact heq ▸ x.property
    let x : X := ⟨z.val, hzX⟩
    have hxlevel : (G.induce X).dist o x ≤ k + 1 := by
      rcases z.property with hp | ⟨y, hy, heq⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with h | h
        · have hx : x = a1 := Subtype.ext h
          rw [hx, ha1]
        · have hx : x = a2 := Subtype.ext h
          rw [hx, ha2]
      · have hyx : y = x := Subtype.ext heq
        rw [← hyx]
        exact Nat.le_trans hy (Nat.le_succ k)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o x
    let w := p.map (Embedding.induce X).toHom
    have hw : ∀ y ∈ w.support, y ∈ U := by
      intro y hy
      obtain ⟨i, hiy, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hy
      have hi' : i ≤ p.length := by simpa only [w, Walk.length_map] using hi
      by_cases hie : i = p.length
      · have hyz : y = z.val := by
          rw [← hiy]
          simp only [w, Walk.getVert_map, hie, Walk.getVert_length]
          rfl
        exact hyz ▸ z.property
      · have hiK : i ≤ k := by omega
        have hd := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
        rw [Walk.take_length, Nat.min_eq_left hi'] at hd
        refine Or.inr ⟨p.getVert i, ?_, ?_⟩
        · change (G.induce X).dist o (p.getVert i) ≤ k
          rw [← hd]
          exact hiK
        · have hi0 : w.getVert i = (p.getVert i).val := by
            change (p.map (Embedding.induce X).toHom).getVert i = _
            rw [Walk.getVert_map]
            simp [Embedding.coe_toHom, Embedding.induce, Embedding.comap_apply]
          exact hi0.symm.trans hiy
    exact ⟨(w.induce U hw).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  letI : Nonempty U := ⟨⟨o.val, ho⟩⟩
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

private theorem exists_induced_path_in_set {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Set V) (a b : U)
    (hconn : (G.induce U).Connected) :
    ∃ p : G.Walk a.val b.val,
      p.IsPath ∧ p.toSubgraph.IsInduced ∧ ∀ x ∈ p.support, x ∈ U := by
  have hU : U ∪ {a.val} = U := Set.union_eq_self_of_subset_right
    (Set.singleton_subset_iff.mpr a.property)
  have hc : (G.induce (U ∪ {a.val})).Connected := hU.symm ▸ hconn
  let b' : ↥(U ∪ {a.val}) := ⟨b.val, Or.inl b.property⟩
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist
    (⟨a.val, Or.inr (Set.mem_singleton a.val)⟩ : ↥(U ∪ {a.val})) b'
  let w := p.map (Embedding.induce (U ∪ {a.val})).toHom
  refine ⟨w, grading_shortest_prefix_isPath G U a.val hc b' p hp,
    grading_shortest_prefix_isInduced G U a.val hc b' p hp, ?_⟩
  intro x hx
  let e : (G.induce (U ∪ {a.val})) ↪g G := Embedding.induce (U ∪ {a.val})
  have hxmap : x ∈ p.support.map e.toHom := by
    rw [← Walk.support_map e.toHom p]
    exact hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hxmap
  exact Set.union_subset (Set.Subset.refl U)
    (Set.singleton_subset_iff.mpr a.property) y.property

/-- Choose the neighbor of the initial anchor one level below it and an
induced return path whose internal vertices lie in still lower levels. -/
theorem closing_return_path {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 a2 : V)
    (hrope : TPerfect.is_rope_setting G X o s Cstar Bstar q1)
    (ha2 : a2 ∈ Subtype.val '' {v : X | (G.induce X).dist o v = s - 1}) :
    ∃ (a1 : V) (P : G.Walk a2 a1),
      a1 ∈ Subtype.val '' {v : X | (G.induce X).dist o v = s - 1} ∧
      G.Adj a1 q1 ∧ P.IsPath ∧ P.toSubgraph.IsInduced ∧
      ∀ x ∈ P.support,
        x = a1 ∨ x = a2 ∨
          x ∈ Subtype.val '' {v : X | (G.induce X).dist o v ≤ s - 2} := by
  obtain ⟨_, hconn, hs, _, hB, hq1, _⟩ := hrope
  rw [hB] at hq1
  obtain ⟨qX, hqX, hqval⟩ := hq1
  obtain ⟨a1X, ha1, hqa1⟩ :=
    previous_level_neighbor G X o qX hconn s (by omega) hqX
  obtain ⟨a2X, ha2X, ha2val⟩ := ha2
  have hs' : s - 1 = (s - 2) + 1 := by omega
  have hc := connected_lower_levels_with_pair G X o a1X a2X hconn (s - 2)
    (ha1.trans hs') (ha2X.trans hs')
  let U : Set V := {a1X.val, a2X.val} ∪
    Subtype.val '' {x : X | (G.induce X).dist o x ≤ s - 2}
  have h1 : a1X.val ∈ U := Or.inl (Set.mem_insert a1X.val {a2X.val})
  have h2 : a2X.val ∈ U := Or.inl (Set.mem_insert_of_mem a1X.val (Set.mem_singleton a2X.val))
  obtain ⟨P, hpath, hinduced, hsupport⟩ := exists_induced_path_in_set G U
    ⟨a2X.val, h2⟩ ⟨a1X.val, h1⟩ hc
  subst a2
  refine ⟨a1X.val, P, ⟨a1X, ha1, rfl⟩, ?_, hpath, hinduced, ?_⟩
  · exact hqval ▸ hqa1.symm
  · intro x hx
    have hxU : x ∈ U := hsupport x hx
    rcases hxU with hx | hx
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)

end TPerfect.Internal
end
