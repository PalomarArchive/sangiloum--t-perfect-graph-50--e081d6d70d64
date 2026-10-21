/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.TStableSetPolytope
import TPerfect.Internal.ZeroOnOddCycle

/-! Zero extension from an arbitrary induced subgraph preserves the
t-stable-set polytope. -/

public section
namespace TPerfect.Internal
open scoped Classical

/-- Extend coordinates on a vertex subset by zero outside that subset. -/
@[expose] noncomputable def inducedZeroExtension {V : Type*}
    (W : Set V) (x : W → ℝ) (v : V) : ℝ :=
  if h : v ∈ W then x ⟨v, h⟩ else 0

/-- Restricting the zero extension recovers the original coordinates. -/
theorem inducedZeroExtension_restrict {V : Type*} (W : Set V) (x : W → ℝ) :
    (fun w : W => inducedZeroExtension W x w.val) = x := by
  funext w
  simp only [inducedZeroExtension, dite_eq_left w.property]

/-- Zero extension preserves coordinate, edge, and odd-cycle inequalities. -/
theorem tStableSetPolytope_zeroExtension_induce
    {V : Type*} [Fintype V] (G : SimpleGraph V) (W : Set V)
    (x : W → ℝ) (hx : x ∈ tStableSetPolytope (G.induce W)) :
    inducedZeroExtension W x ∈ tStableSetPolytope G := by
  classical
  obtain ⟨hcoord, hedge, hcycle⟩ := hx
  have hval (w : W) : inducedZeroExtension W x w.val = x w :=
    congrFun (inducedZeroExtension_restrict W x) w
  have hzero (v : V) (hv : v ∉ W) : inducedZeroExtension W x v = 0 := by
    simp only [inducedZeroExtension, dite_eq_right hv]
  have hbounds (v : V) :
      0 ≤ inducedZeroExtension W x v ∧ inducedZeroExtension W x v ≤ 1 := by
    by_cases hv : v ∈ W
    · simpa only [inducedZeroExtension, dite_eq_left hv] using hcoord ⟨v, hv⟩
    · rw [hzero v hv]
      exact ⟨le_refl 0, zero_le_one⟩
  have hedges (u v : V) (huv : G.Adj u v) :
      inducedZeroExtension W x u + inducedZeroExtension W x v ≤ 1 := by
    by_cases hu : u ∈ W
    · by_cases hv : v ∈ W
      · simpa only [inducedZeroExtension, dite_eq_left hu, dite_eq_left hv] using
          hedge ⟨u, hu⟩ ⟨v, hv⟩ (SimpleGraph.induce_adj.mpr huv)
      · rw [hzero v hv, add_zero]
        exact (hbounds u).2
    · rw [hzero u hu, zero_add]
      exact (hbounds v).2
  refine ⟨hbounds, hedges, ?_⟩
  intro v C hC hodd
  by_cases hW : ∀ w ∈ C.support, w ∈ W
  · let D := C.induce W hW
    have hmap : D.map (SimpleGraph.Embedding.induce W).toHom = C :=
      C.map_induce hW
    have hD : D.IsCycle := by
      apply (SimpleGraph.Walk.isCycle_map_iff_of_injective
        (f := (SimpleGraph.Embedding.induce W).toHom) Subtype.val_injective).mp
      rw [hmap]
      exact hC
    have hlen : D.length = C.length := by
      have h := congrArg SimpleGraph.Walk.length hmap
      exact (SimpleGraph.Walk.length_map _ _).symm.trans h
    have hbound := hcycle _ D hD (by simpa only [hlen] using hodd)
    have hs : C.support.toFinset = D.support.toFinset.image Subtype.val := by
      have heq : (D.map (SimpleGraph.Embedding.induce W).toHom).support = C.support :=
        congrArg (fun p : G.Walk v v => p.support) hmap
      ext w
      simp only [List.mem_toFinset, Finset.mem_image]
      rw [← heq, SimpleGraph.Walk.support_map]
      simp only [List.mem_map]
      rfl
    have hsum : (∑ w ∈ C.support.toFinset, inducedZeroExtension W x w) =
        ∑ w ∈ D.support.toFinset, x w := by
      rw [hs, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro w _
        exact hval w
      · intro a _ b _ hab
        exact Subtype.val_injective hab
    rw [hsum]
    rw [hlen] at hbound
    convert hbound using 1
    congr 1
    ext w
    simp only [List.mem_toFinset]
  · obtain ⟨z, hz⟩ := not_forall.mp hW
    obtain ⟨hz, hzW⟩ := Classical.not_imp.mp hz
    exact odd_cycle_sum_le_of_zero G (inducedZeroExtension W x) hedges C hC hodd
      hz (hzero z hzW)

end TPerfect.Internal
