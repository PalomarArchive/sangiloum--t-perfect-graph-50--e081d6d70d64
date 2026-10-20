/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.ClosedBall
public import TPerfect.OddGirthAtLeast
import TPerfect.Internal.PrescribedJointFarComponent
import TPerfect.Internal.GradingBlockCore

/-! The neighbour-deletion component and one-sided retained set in
the source manuscript. All component and boundary witnesses are constructed. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The component containing the actual far connected set has a boundary
vertex adjacent to the deleted anchor. -/
theorem opposite_neighbor_component_boundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X D : Set V) (w : V)
    (hX : (G.induce X).Connected) (hneigh : ∃ x ∈ X, G.Adj w x)
    (hDX : D ⊆ X) (hD : (G.induce D).Connected)
    (hfar : Disjoint D (closedBall G w 6)) :
    ∃ K : (G.induce (X \ G.neighborSet w)).ConnectedComponent,
      let E := Subtype.val '' K.supp
      D ⊆ E ∧ E ⊆ X ∧ (G.induce E).Connected ∧
      (∀ x ∈ E, ¬ G.Adj w x) ∧
      ∃ z ∈ X, z ∉ E ∧ G.Adj w z ∧ ∃ x ∈ E, G.Adj x z := by
  classical
  let Y := X \ G.neighborSet w
  have hDY : D ⊆ Y := by
    intro d hd
    refine ⟨hDX hd, ?_⟩
    intro hwd
    have hdist : G.edist w d ≤ (6 : ℕ∞) := by
      have hadj : G.Adj w d := hwd
      rw [G.edist_eq_one_iff_adj.mpr hadj]
      norm_num
    exact Set.disjoint_left.mp hfar hd hdist
  obtain ⟨d⟩ := hD.nonempty
  let dY : Y := ⟨d.val, hDY d.property⟩
  let K := (G.induce Y).connectedComponentMk dY
  let E : Set V := Subtype.val '' K.supp
  let f : (G.induce D) →g G.induce Y :=
    { toFun := fun x => ⟨x.val, hDY x.property⟩, map_rel' := fun h => h }
  have hDE : D ⊆ E := by
    intro x hx
    refine ⟨⟨x, hDY hx⟩, ?_, rfl⟩
    apply (K.mem_supp_iff _).mpr
    exact ConnectedComponent.sound ((hD.preconnected ⟨x, hx⟩ d).map f)
  have hEX : E ⊆ X := by
    rintro x ⟨y, _, rfl⟩
    exact y.property.1
  have hanti : ∀ x ∈ E, ¬ G.Adj w x := by
    rintro x ⟨y, _, rfl⟩
    exact y.property.2
  have hEconn : (G.induce E).Connected :=
    (prescribedInduceImageIso G Y K.supp).connected_iff.mp K.connected_toSimpleGraph
  obtain ⟨a, haX, hwa⟩ := hneigh
  have haE : a ∉ E := fun h => hanti a h hwa
  obtain ⟨p⟩ := hX.preconnected ⟨d.val, hDX d.property⟩ ⟨a, haX⟩
  obtain ⟨e, _, heE, heout⟩ := p.exists_boundary_dart
    {x : X | x.val ∈ E} (hDE d.property) haE
  have hwz : G.Adj w e.snd.val := by
    by_contra hn
    let zY : Y := ⟨e.snd.val, e.snd.property, hn⟩
    obtain ⟨xY, hxK, hxe⟩ := heE
    have hxz : (G.induce Y).Adj xY zY := by
      change G.Adj xY.val e.snd.val
      rw [hxe]
      exact e.adj
    exact heout ⟨zY, K.mem_supp_of_adj_mem_supp hxK hxz, rfl⟩
  exact ⟨K, hDE, hEX, hEconn, hanti, e.snd.val, e.snd.property,
    heout, hwz, e.fst.val, heE, e.adj⟩

/-- The actual component and its boundary give either of the two source
retained sets, with exactly one endpoint having neighbours in that set. -/
theorem opposite_separator {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X D : Set V) (u w : V)
    (hodd : OddGirthAtLeast G 15) (huw : G.Adj u w)
    (hX : (G.induce X).Connected) (hneigh : ∃ x ∈ X, G.Adj w x)
    (hDX : D ⊆ X) (hD : (G.induce D).Connected)
    (hfar : Disjoint D (closedBall G w 6)) :
    ∃ K : (G.induce (X \ G.neighborSet w)).ConnectedComponent,
      let E := Subtype.val '' K.supp
      D ⊆ E ∧ E ⊆ X ∧ (G.induce E).Connected ∧
      ∃ z ∈ X, z ∉ E ∧ G.Adj w z ∧ (∃ x ∈ E, G.Adj x z) ∧
      ∃ U : Set V, D ⊆ U ∧ U ⊆ X ∧ (G.induce U).Connected ∧
        ((U = E ∧ (∃ x ∈ U, G.Adj u x) ∧ (∀ x ∈ U, ¬ G.Adj w x)) ∨
         (U = E ∪ {z} ∧ (∃ x ∈ U, G.Adj w x) ∧ (∀ x ∈ U, ¬ G.Adj u x))) := by
  classical
  obtain ⟨K, hDE, hEX, hEc, hanti, z, hzX, hzE, hwz, x, hxE, hxz⟩ :=
    opposite_neighbor_component_boundary G X D w hX hneigh hDX hD hfar
  let E : Set V := Subtype.val '' K.supp
  refine ⟨K, hDE, hEX, hEc, z, hzX, hzE, hwz, ⟨x, hxE, hxz⟩, ?_⟩
  by_cases huE : ∃ y ∈ E, G.Adj u y
  · exact ⟨E, hDE, hEX, hEc, Or.inl ⟨rfl, huE, hanti⟩⟩
  · have huz : ¬ G.Adj u z :=
      (exists_even_walk_le_two_and_not_adj_of_common_parent hodd huw.symm hwz).2
    refine ⟨E ∪ {z}, fun y hy => Or.inl (hDE hy), ?_, ?_, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · rintro y (hy | hy)
      · exact hEX hy
      · exact Set.mem_singleton_iff.mp hy ▸ hzX
    · exact G.connected_induce_union hEc.preconnected Preconnected.of_subsingleton
        hxE (Set.mem_singleton z) hxz
    · exact ⟨z, Or.inr rfl, hwz⟩
    · rintro y (hy | hy) huy
      · exact huE ⟨y, hy, huy⟩
      · exact huz (Set.mem_singleton_iff.mp hy ▸ huy)

end TPerfect.Internal
end
