module
import TPerfect.Internal.TContractionFacts
public import TPerfect.Internal.TContractionLift
import TPerfect.Internal.TStableClosedWalk
import TPerfect.Internal.WalkInduceFacts
import Mathlib.Data.List.Nodup

/-! Feasibility of the literal lift for a contraction at a stable neighborhood. -/
public section
namespace TPerfect.Internal
open SimpleGraph
open scoped BigOperators Classical

private theorem deleted_walk_length {V : Type*} [Finite V] (G : SimpleGraph V)
    (u : V) (hs : G.IsIndepSet (G.neighborSet u)) {a b : V} (P : G.Walk a b)
    (hp : ∀ z ∈ P.support, z ≠ u) :
    ((P.induce {z | z ≠ u} hp).map (tContractionDeleteHom G u hs)).length = P.length := by
  calc
    ((P.induce {z | z ≠ u} hp).map (tContractionDeleteHom G u hs)).length =
        (P.induce {z | z ≠ u} hp).length := Walk.length_map _ _
    _ = P.length := walk_induce_length P _ hp

private theorem deleted_walk_support {V : Type*} [Finite V] (G : SimpleGraph V)
    (u : V) (hs : G.IsIndepSet (G.neighborSet u)) {a b : V} (P : G.Walk a b)
    (hp : ∀ z ∈ P.support, z ≠ u) :
    ((P.induce {z | z ≠ u} hp).map (tContractionDeleteHom G u hs)).support =
      P.support.map (Quotient.mk (closedStarSetoid G u)) := by
  induction P with
  | nil => rfl
  | cons h P ih =>
    simp only [Walk.induce_cons, Walk.map_cons, Walk.support_cons, List.map_cons]
    congr 1
    exact ih (by intro z hz; exact hp z (List.mem_cons_of_mem _ hz))

private theorem lifted_cycle_sum {V : Type*} (G : SimpleGraph V) {v : V}
    (C : G.Walk v v) (hc : C.IsCycle) (y : V → ℝ) :
    (C.support.tail.map y).sum = ∑ z ∈ C.support.toFinset, y z := by
  classical
  have ht : C.support.toFinset = C.support.tail.toFinset := by
    rw [← C.cons_tail_support, List.toFinset_cons]
    exact Finset.insert_eq_of_mem
      (List.mem_toFinset.mpr (C.end_mem_tail_support hc.not_nil))
  rw [ht]
  exact (List.sum_toFinset _ hc.support_nodup).symm

private theorem lifted_spliced_sum {V : Type*} [Finite V] (G : SimpleGraph V)
    (u : V) (hs : G.IsIndepSet (G.neighborSet u))
    (x : Quotient (closedStarSetoid G u) → ℝ) {a b : V}
    (P : G.Walk a b) (hp : ∀ z ∈ P.support, z ≠ u)
    (ha : G.Adj u a) (hb : G.Adj b u) :
    (((P.concat hb).cons ha).support.tail.map (tContractionLift G u hs x)).sum =
      ((P.support.map (Quotient.mk (closedStarSetoid G u))).tail.map x).sum + 1 := by
  classical
  let y := tContractionLift G u hs x
  have hy : ∀ z ∈ P.support, y z = x (Quotient.mk _ z) := by
    intro z hz
    exact if_neg (hp z hz)
  have he : P.support.map y = P.support.map (fun z => x (Quotient.mk _ z)) :=
    List.map_congr_left hy
  have haq := (closed_star_mk_eq_hub_iff G u a).mpr (Or.inr ha)
  have ht : (P.support.tail.map y).sum =
      ((P.support.map (Quotient.mk (closedStarSetoid G u))).tail.map x).sum := by
    have ht := congrArg List.tail he
    simpa only [List.map_tail, List.map_map, Function.comp_def] using congrArg List.sum ht
  change (((P.concat hb).cons ha).support.tail.map y).sum = _
  simp only [Walk.support_cons, List.tail_cons, Walk.support_concat,
    List.map_concat, List.sum_concat]
  have ht' : (P.support.tail.map y).sum =
      ((P.support.tail.map (Quotient.mk (closedStarSetoid G u))).map x).sum := by
    simpa only [List.map_tail] using ht
  rw [← P.cons_tail_support]
  simp only [List.map_cons, List.map_append, List.map_singleton, List.sum_cons,
    List.sum_append, List.sum_singleton, List.tail_cons, ht']
  dsimp only [y, tContractionLift]
  rw [if_neg ha.ne.symm, if_pos rfl, haq]
  simp
  ring

private theorem lifted_avoiding_sum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (hs : G.IsIndepSet (G.neighborSet u))
    (x : Quotient (closedStarSetoid G u) → ℝ)
    (hx : letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
      x ∈ tStableSetPolytope (tContraction G u hs))
    {v : V} (C : G.Walk v v) (hodd : Odd C.length)
    (havoid : ∀ z ∈ C.support, z ≠ u) :
    (C.support.tail.map (tContractionLift G u hs x)).sum ≤
      ((C.length : ℝ) - 1) / 2 := by
  classical
  letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
  let D := (C.induce {z | z ≠ u} havoid).map (tContractionDeleteHom G u hs)
  have hl : D.length = C.length := deleted_walk_length G u hs C havoid
  have hd := tStable_closedWalk_odd_sum_le (tContraction G u hs) x hx D (hl.symm ▸ hodd)
  have hsupport : D.support = C.support.map (Quotient.mk (closedStarSetoid G u)) :=
    deleted_walk_support G u hs C havoid
  have hmap : C.support.map (tContractionLift G u hs x) =
      C.support.map (fun z => x (Quotient.mk (closedStarSetoid G u) z)) := by
    apply List.map_congr_left
    intro z hz
    exact if_neg (havoid z hz)
  have ht := congrArg List.tail hmap
  have hw : (C.support.tail.map (tContractionLift G u hs x)).sum =
      (D.support.tail.map x).sum := by
    rw [hsupport]
    simpa only [← List.map_tail, List.map_map, Function.comp_def] using congrArg List.sum ht
  rw [hw]
  simpa only [hl] using hd

private theorem lifted_containing_sum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (hs : G.IsIndepSet (G.neighborSet u))
    (x : Quotient (closedStarSetoid G u) → ℝ)
    (hx : letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
      x ∈ tStableSetPolytope (tContraction G u hs))
    (C : G.Walk u u) (hc : C.IsCycle) (ho : Odd C.length) :
    (C.support.tail.map (tContractionLift G u hs x)).sum ≤
      ((C.length : ℝ) - 1) / 2 := by
  classical
  letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
  cases C with
  | nil => exact (hc.not_nil Walk.Nil.nil).elim
  | @cons _ a _ ha p =>
    have hp : p.IsPath := (Walk.cons_isCycle_iff p ha).mp hc |>.1
    have hpn : ¬ p.Nil := Walk.not_nil_of_isCycle_cons hc
    have hb : G.Adj p.penultimate u := p.adj_penultimate hpn
    let P := p.dropLast
    have heq : p = P.concat hb := (Walk.concat_dropLast hb).symm
    have hnodup : (P.support.concat u).Nodup := by
      simpa only [heq, Walk.support_concat, List.concat_eq_append] using hp.support_nodup
    have hnot : u ∉ P.support := ((List.nodup_concat _ _).mp hnodup).1
    have havoid : ∀ z ∈ P.support, z ≠ u := by
      intro z hz he
      exact hnot (he ▸ hz)
    have haq := (closed_star_mk_eq_hub_iff G u a).mpr (Or.inr ha)
    have hbq := (closed_star_mk_eq_hub_iff G u p.penultimate).mpr (Or.inr hb.symm)
    let M := (P.induce {z | z ≠ u} havoid).map (tContractionDeleteHom G u hs)
    let D := M.copy rfl (hbq.trans haq.symm)
    have hlD : D.length = P.length := by
      calc
        D.length = M.length := Walk.length_copy _ _ _
        _ = P.length := deleted_walk_length G u hs P havoid
    have hsD : D.support = P.support.map (Quotient.mk (closedStarSetoid G u)) := by
      calc
        D.support = M.support := Walk.support_copy _ _ _
        _ = P.support.map (Quotient.mk (closedStarSetoid G u)) :=
          deleted_walk_support G u hs P havoid
    have hlC : (p.cons ha).length = P.length + 2 := by
      have hl := congrArg Walk.length heq
      simp only [Walk.length_concat] at hl
      rw [Walk.length_cons]
      omega
    have hoD : Odd D.length := by
      rw [hlD]
      simp only [Nat.odd_iff] at ho ⊢
      omega
    have hd := tStable_closedWalk_odd_sum_le (tContraction G u hs) x hx D hoD
    have hw : ((p.cons ha).support.tail.map (tContractionLift G u hs x)).sum =
        (D.support.tail.map x).sum + 1 := by
      rw [hsD]
      have hh := lifted_spliced_sum G u hs x P havoid ha hb
      simpa only [← heq] using hh
    have hlR : ((p.cons ha).length : ℝ) = (D.length : ℝ) + 2 := by
      exact_mod_cast (hlD ▸ hlC)
    rw [hw]
    calc
      (D.support.tail.map x).sum + 1 ≤ ((D.length : ℝ) - 1) / 2 + 1 :=
        add_le_add_left hd 1
      _ = (((p.cons ha).length : ℝ) - 1) / 2 := by rw [hlR]; ring

/-- Feasibility in the canonical contraction lifts to feasibility in the original graph. -/
theorem tContractionLift_mem_tStableSetPolytope {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (x : Quotient (closedStarSetoid G v) → ℝ)
    (hx : letI := Fintype.ofFinite (Quotient (closedStarSetoid G v))
      x ∈ TPerfect.tStableSetPolytope (TPerfect.tContraction G v hs)) :
    tContractionLift G v hs x ∈ TPerfect.tStableSetPolytope G := by
  classical
  obtain ⟨hcoord, hedge⟩ := tContractionLift_bounds G v hs x hx
  refine ⟨hcoord, hedge, ?_⟩
  intro a C hc ho
  rw [← lifted_cycle_sum G C hc]
  by_cases hv : v ∈ C.support
  · have hrot := hc.rotate hv
    have hl : (C.rotate v hv).length = C.length := Walk.length_rotate C v hv
    have hw := ((C.support_rotate v hv).perm.map (tContractionLift G v hs x)).sum_eq
    rw [← hw]
    have hh := lifted_containing_sum_le G v hs x hx (C.rotate v hv) hrot (hl.symm ▸ ho)
    simpa only [hl] using hh
  · exact lifted_avoiding_sum_le G v hs x hx C ho (by
      intro z hz he
      exact hv (he ▸ hz))

end TPerfect.Internal
end
