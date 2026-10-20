module
public import TPerfect.QuasiFiveArithmeticRopeV2
import TPerfect.Internal.RopeThreeArcParity
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Actual three odd arcs through ordered anchors of the cyclic rope. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem swap_cycle_parts {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (r : G.Walk v u) (X : Set V)
    (h : (p.append r).IsCycle ∧ (p.append r).toSubgraph.IsInduced ∧
      ∀ x ∈ (p.append r).support, x ∈ X) :
    (r.append p).IsCycle ∧ (r.append p).toSubgraph.IsInduced ∧
      ∀ x ∈ (r.append p).support, x ∈ X := by
  have hc : (r.append p).IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simpa only [Walk.edges_append, List.nodup_append_comm] using h.1.edges_nodup
    · intro he
      have hz := congrArg Walk.length he
      have hl := h.1.three_le_length
      simp only [Walk.length_append, Walk.length_nil] at hz hl
      omega
    · simpa only [Walk.tail_support_append, List.nodup_append_comm] using h.1.support_nodup
  refine ⟨hc, ?_, ?_⟩
  · simpa only [Walk.toSubgraph_append, sup_comm] using h.2.1
  · intro x hx
    apply h.2.2 x
    simpa only [Walk.mem_support_append_iff, or_comm] using hx

/-- The actual cyclic traversal is cut by any three ordered anchors into three odd arcs. -/
theorem rope_three_odd_arcs_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (q : Fin 5 → V)
    (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1)))
    (hrope : is_quasi_five_arithmetic_rope_v2 G X q Q)
    (i j k : Fin 5) (hij : i.val < j.val) (hjk : j.val < k.val) :
    ∃ (A : G.Walk (q i) (q j)) (B : G.Walk (q j) (q k))
      (D : G.Walk (q k) (q i)),
      Odd A.length ∧ Odd B.length ∧ Odd D.length ∧
      (A.append (B.append D)).IsCycle ∧
      (A.append (B.append D)).toSubgraph.IsInduced ∧
      ∀ v ∈ (A.append (B.append D)).support, v ∈ X := by
  classical
  obtain ⟨choice, ha, hb, hd⟩ := rope_three_arc_parity (fun t h => (Q t h).length)
    hrope.2.2.1 hrope.2.2.2.1 i j k hij hjk
  let p0 : G.Walk (q 0) (q 1) := Q 0 (choice 0)
  let p1 : G.Walk (q 1) (q 2) := Q 1 (choice 1)
  let p2 : G.Walk (q 2) (q 3) := Q 2 (choice 2)
  let p3 : G.Walk (q 3) (q 4) := Q 3 (choice 3)
  let p4 : G.Walk (q 4) (q 0) := Q 4 (choice 4)
  have hlen (t : Fin 5) : (Q t (choice t)).length =
      (![p0.length, p1.length, p2.length, p3.length, p4.length] : Fin 5 → ℕ) t := by
    fin_cases t <;> rfl
  simp_rw [hlen] at ha hb hd
  have h0 : (p0.append (p1.append (p2.append (p3.append p4)))).IsCycle ∧
      (p0.append (p1.append (p2.append (p3.append p4)))).toSubgraph.IsInduced ∧
      ∀ v ∈ (p0.append (p1.append (p2.append (p3.append p4)))).support, v ∈ X := by
    refine ⟨(hrope.2.2.2.2.1 choice).1, (hrope.2.2.2.2.1 choice).2, ?_⟩
    intro v hv
    simp only [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv | hv | hv | hv
    · exact hrope.2.1 0 _ v hv
    · exact hrope.2.1 1 _ v hv
    · exact hrope.2.1 2 _ v hv
    · exact hrope.2.1 3 _ v hv
    · exact hrope.2.1 4 _ v hv
  have h1 := swap_cycle_parts p0 (p1.append (p2.append (p3.append p4))) X h0
  have h2 := swap_cycle_parts p1 (p2.append (p3.append (p4.append p0))) X
    (by simpa only [Walk.append_assoc] using h1)
  simp only [Walk.append_assoc] at h1 h2
  fin_cases i <;> fin_cases j <;> simp only [Nat.reduceLT] at hij <;>
    fin_cases k <;> simp only [Nat.reduceLT] at hjk
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨p0, p1, (p2.append (p3.append p4)), ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · simpa only [Walk.length_append, Nat.add_assoc] using hd
    · simpa only [Walk.append_assoc] using h0
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨p0, (p1.append p2), (p3.append p4), ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · simpa only [Walk.length_append, Nat.add_assoc] using hd
    · simpa only [Walk.append_assoc] using h0
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨p0, (p1.append (p2.append p3)), p4, ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · simpa only [Walk.length_append, Nat.add_assoc] using hd
    · simpa only [Walk.append_assoc] using h0
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨(p0.append p1), p2, (p3.append p4), ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · simpa only [Walk.length_append, Nat.add_assoc] using hd
    · simpa only [Walk.append_assoc] using h0
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨(p0.append p1), (p2.append p3), p4, ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · simpa only [Walk.length_append, Nat.add_assoc] using hd
    · simpa only [Walk.append_assoc] using h0
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨(p0.append (p1.append p2)), p3, p4, ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · simpa only [Walk.length_append, Nat.add_assoc] using hd
    · simpa only [Walk.append_assoc] using h0
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨p1, p2, (p3.append (p4.append p0)), ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · convert hd using 1
      simp only [Walk.length_append]
      omega
    · simpa only [Walk.append_assoc] using h1
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨p1, (p2.append p3), (p4.append p0), ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · convert hd using 1
      simp only [Walk.length_append]
      omega
    · simpa only [Walk.append_assoc] using h1
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨(p1.append p2), p3, (p4.append p0), ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · convert hd using 1
      simp only [Walk.length_append]
      omega
    · simpa only [Walk.append_assoc] using h1
  · norm_num [Finset.sum_filter, Fin.sum_univ_succ] at ha hb hd
    refine ⟨p2, p3, (p4.append (p0.append p1)), ?_, ?_, ?_, ?_⟩
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ha
    · simpa only [Walk.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using hb
    · convert hd using 1
      simp only [Walk.length_append]
      omega
    · simpa only [Walk.append_assoc] using h2

end TPerfect.Internal
end
