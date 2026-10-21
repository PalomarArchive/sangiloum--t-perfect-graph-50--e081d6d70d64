/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.ClosedBall
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The retained-set construction in prescribed parity Step 2 (the source manuscript).
This ordinary conditional helper does not assert prescribed extension existence. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- Join the far connected set to the anchor by a shortest path inside `X ∪ {qhat}`.
The retained set has exactly one neighbour of the anchor. Shortestness is measured
inside the induced graph; only a lower bound uses ambient extended distance. -/
theorem prescribed_retained_connector {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X D : Set V) (qhat : V)
    (hX : (G.induce X).Connected) (hq : qhat ∉ X)
    (hneigh : ∃ x ∈ X, G.Adj qhat x)
    (hDX : D ⊆ X) (hD : (G.induce D).Connected)
    (hfar : Disjoint D (TPerfect.closedBall G qhat 6)) :
    let U := X ∪ {qhat}
    let a : U := ⟨qhat, Or.inr rfl⟩
    ∃ d : D, ∃ p : (G.induce U).Walk a ⟨d.val, Or.inl (hDX d.property)⟩,
      let T := p.map (Embedding.induce U).toHom
      let X0 := D ∪ ({x | x ∈ T.support} \ {qhat})
      p.IsPath ∧
      (∀ (d' : D) (p' : (G.induce U).Walk a ⟨d'.val, Or.inl (hDX d'.property)⟩),
        p.length ≤ p'.length) ∧
      7 ≤ T.length ∧ D ⊆ X0 ∧ X0 ⊆ X ∧ (G.induce X0).Connected ∧ qhat ∉ X0 ∧
      ∃ w : V, w = T.snd ∧ w ∈ X0 ∧ G.Adj qhat w ∧
        (∀ x ∈ X0, G.Adj qhat x → x = w) ∧ w ∉ D := by
  classical
  dsimp only
  let U := X ∪ {qhat}
  let a : U := ⟨qhat, Or.inr rfl⟩
  let e : D → U := fun d => ⟨d.val, Or.inl (hDX d.property)⟩
  obtain ⟨x, hx, hqx⟩ := hneigh
  have hU : (G.induce U).Connected :=
    G.connected_induce_union hX.preconnected Preconnected.of_subsingleton
      hx (Set.mem_singleton qhat) hqx.symm
  haveI : Nonempty D := hD.nonempty
  obtain ⟨d, _, hdmin⟩ := Finset.exists_min_image (Finset.univ : Finset D)
    (fun d => (G.induce U).dist a (e d)) Finset.univ_nonempty
  obtain ⟨p, hp, hplen⟩ := hU.exists_path_of_dist a (e d)
  let T := p.map (Embedding.induce U).toHom
  have hTp : T.IsPath := p.map_isPath_of_injective Subtype.val_injective hp
  have hfar' : ∀ y ∈ D, (6 : ℕ∞) < G.edist qhat y := by
    intro y hy
    exact lt_of_not_ge (fun h => Set.disjoint_left.mp hfar hy h)
  have hlen : 7 ≤ T.length := by
    have h := lt_of_lt_of_le (hfar' d.val d.property) (edist_le T)
    have : 6 < T.length := ENat.coe_lt_coe.mp h
    omega
  have hn : ¬T.Nil := by
    rw [Walk.nil_iff_length_eq]
    omega
  have hsupport : qhat :: T.tail.support = T.support := T.cons_support_tail hn
  have hnot : qhat ∉ T.tail.support := by
    have h := hTp.support_nodup
    rw [← hsupport, List.nodup_cons] at h
    exact h.1
  have htail : {y | y ∈ T.tail.support} = {y | y ∈ T.support} \ {qhat} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
    rw [← hsupport, List.mem_cons]
    constructor
    · intro hy
      exact ⟨Or.inr hy, fun heq => hnot (heq ▸ hy)⟩
    · rintro ⟨hy | hy, hne⟩
      · exact False.elim (hne hy)
      · exact hy
  have htailX : {y | y ∈ T.tail.support} ⊆ X := by
    intro y hy
    have hyT : y ∈ T.support := hsupport ▸ List.mem_cons_of_mem qhat hy
    have hyU : y ∈ U := by
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp ((Walk.support_map _ p) ▸ hyT)
      exact z.property
    rcases hyU with hyX | hyq
    · exact hyX
    · exact False.elim (hnot ((Set.mem_singleton_iff.mp hyq) ▸ hy))
  have hconn : (G.induce (D ∪ {y | y ∈ T.tail.support})).Connected :=
    G.induce_union_connected hD.preconnected T.tail.connected_induce_support.preconnected
      ⟨d.val, d.property, T.tail.end_mem_support⟩
  have hnoD : ∀ y ∈ D, ¬G.Adj qhat y := by
    intro y hy ha
    have hd := hfar' y hy
    rw [edist_eq_one_iff_adj.mpr ha] at hd
    norm_num at hd
  have hone : ∀ y ∈ T.support, G.Adj qhat y → y = T.snd := by
    intro y hy ha
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have hi' : (p.getVert i).val = y := by
      have hi0 : T.getVert i = (p.getVert i).val := by
        change (p.map (Embedding.induce U).toHom).getVert i = _
        rw [Walk.getVert_map]
        simp [Embedding.coe_toHom, Embedding.induce, Embedding.comap_apply]
      exact hi0.symm.trans hi
    have ha' : (G.induce U).Adj a (p.getVert i) := by
      change G.Adj qhat (p.getVert i).val
      rw [hi']
      exact ha
    have hprefix := length_eq_dist_of_subwalk hplen (p.isSubwalk_take i)
    rw [Walk.take_length, dist_eq_one_iff_adj.mpr ha'] at hprefix
    have hil' : i ≤ p.length := by simpa only [T, Walk.length_map] using hil
    rw [Nat.min_eq_left hil'] at hprefix
    subst i
    simpa only [Walk.snd] using hi.symm
  refine ⟨d, p, hp, ?_, hlen, Set.subset_union_left, ?_, ?_, ?_, T.snd, rfl, ?_,
    T.adj_snd hn, ?_, ?_⟩
  · intro d' p'
    exact hplen.trans_le ((hdmin d' (Finset.mem_univ d')).trans (dist_le p'))
  · rw [← htail]
    exact Set.union_subset hDX htailX
  · rw [← htail]
    exact hconn
  · intro hq0
    rw [← htail] at hq0
    exact hq (Set.union_subset hDX htailX hq0)
  · exact Or.inr (htail ▸ T.tail.start_mem_support)
  · intro y hy ha
    rcases hy with hyD | hyT
    · exact False.elim (hnoD y hyD ha)
    · exact hone y hyT.1 ha
  · intro hwD
    exact hnoD T.snd hwD (T.adj_snd hn)

end TPerfect.Internal
