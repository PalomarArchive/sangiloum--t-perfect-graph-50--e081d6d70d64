module
public import TPerfect.TStableSetPolytope

/-! Multiplicity-sensitive closed-walk inequalities derived from TSTAB constraints. -/
public section
namespace TPerfect.Internal
open SimpleGraph
open scoped BigOperators Classical

private def walkWeight {V : Type*} {G : SimpleGraph V} (x : V → ℝ)
    {u v : V} (p : G.Walk u v) : ℝ := (p.support.tail.map x).sum

private theorem walkWeight_append {V : Type*} {G : SimpleGraph V} (x : V → ℝ)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkWeight x (p.append q) = walkWeight x p + walkWeight x q := by
  simp only [walkWeight, Walk.tail_support_append, List.map_append, List.sum_append]

private theorem walkWeight_cons {V : Type*} {G : SimpleGraph V} (x : V → ℝ)
    {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkWeight x (p.cons h) = x v + walkWeight x p := by
  cases p <;> simp [walkWeight]

private theorem walkWeight_edge_bound {V : Type*} {G : SimpleGraph V} (x : V → ℝ)
    (he : ∀ u v, G.Adj u v → x u + x v ≤ 1) {u v : V} (p : G.Walk u v) :
    2 * walkWeight x p ≤ p.length + x v - x u := by
  induction p with
  | nil => simp [walkWeight]
  | @cons u w v h p ih =>
    rw [walkWeight_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hh := he u w h
    linarith

private theorem nonpath_split {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b), ¬ p.IsPath →
      ∃ (w : V) (pre : G.Walk a w) (loop : G.Walk w w) (post : G.Walk w b),
        0 < loop.length ∧ p = pre.append (loop.append post) := by
  intro a b p
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    intro hn
    by_cases hp : p.IsPath
    · have ha : a ∈ p.support := by
        rw [Walk.cons_isPath_iff] at hn
        tauto
      refine ⟨a, .nil, (p.takeUntil a ha).cons h, p.dropUntil a ha, ?_, ?_⟩
      · simp
      · simp only [Walk.nil_append, Walk.cons_append, Walk.take_spec]
    · obtain ⟨w, pre, loop, post, hl, heq⟩ := ih hp
      exact ⟨w, pre.cons h, loop, post, hl, by rw [heq]; rfl⟩

private theorem cycle_walkWeight_eq {V : Type*} {G : SimpleGraph V} (x : V → ℝ)
    {v : V} (C : G.Walk v v) (hC : C.IsCycle) :
    walkWeight x C = ∑ w ∈ C.support.toFinset, x w := by
  have ht : C.support.toFinset = C.support.tail.toFinset := by
    rw [← C.cons_tail_support, List.toFinset_cons]
    exact Finset.insert_eq_of_mem
      (List.mem_toFinset.mpr (C.end_mem_tail_support hC.not_nil))
  rw [ht]
  exact (List.sum_toFinset _ hC.support_nodup).symm

private theorem closed_odd_weight_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → ℝ) (hx : x ∈ TPerfect.tStableSetPolytope G)
    (N : ℕ) : ∀ (v : V) (C : G.Walk v v), C.length = N → Odd C.length →
      walkWeight x C ≤ ((C.length : ℝ) - 1) / 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro v C hlen hodd
    by_cases hcycle : C.IsCycle
    · rw [cycle_walkWeight_eq x C hcycle]
      exact hx.2.2 v C hcycle hodd
    · cases C with
      | nil => simp at hodd
      | @cons _ w _ h p =>
        have hp : ¬ p.IsPath := by
          intro hp
          have hne1 : (p.cons h).length ≠ 1 := by
            intro heq
            exact ((p.cons h).adj_of_length_eq_one heq).ne rfl
          have hlen3 : 3 ≤ (p.cons h).length := by
            have ho := Nat.odd_iff.mp hodd
            have hl : 0 < (p.cons h).length := by simp
            omega
          apply hcycle
          apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
          exact ⟨by simpa using hp, hlen3⟩
        obtain ⟨z, pre, loop, post, hloop, hsplit⟩ := nonpath_split p hp
        let D : G.Walk v v := (pre.cons h).append post
        have hlength : (p.cons h).length = loop.length + D.length := by
          dsimp only [D]
          simp only [hsplit, Walk.length_cons, Walk.length_append]
          omega
        have hDpos : 0 < D.length := by
          dsimp only [D]
          simp only [Walk.length_append, Walk.length_cons]
          omega
        have hLlt : loop.length < N := by omega
        have hDlt : D.length < N := by omega
        have hweight : walkWeight x (p.cons h) = walkWeight x loop + walkWeight x D := by
          dsimp only [D]
          rw [walkWeight_cons, hsplit, walkWeight_append, walkWeight_append,
            walkWeight_append, walkWeight_cons]
          ring
        have hlenR : ((p.cons h).length : ℝ) = (loop.length : ℝ) + D.length := by
          exact_mod_cast hlength
        have hpar : Odd loop.length ∨ Odd D.length := by
          simp only [Nat.odd_iff] at hodd ⊢
          omega
        rcases hpar with ho | ho
        · have hb := ih loop.length hLlt z loop rfl ho
          have hd : 2 * walkWeight x D ≤ D.length := by
            simpa using walkWeight_edge_bound x hx.2.1 D
          rw [hweight]
          linarith
        · have hb := ih D.length hDlt v D rfl ho
          have hd : 2 * walkWeight x loop ≤ loop.length := by
            simpa using walkWeight_edge_bound x hx.2.1 loop
          rw [hweight]
          linarith

/-- The edge constraints bound the sum with multiplicities along every closed walk. -/
theorem tStable_closedWalk_sum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → ℝ) (hx : x ∈ TPerfect.tStableSetPolytope G)
    {v : V} (C : G.Walk v v) :
    (C.support.tail.map x).sum ≤ (C.length : ℝ) / 2 := by
  have hb : 2 * walkWeight x C ≤ C.length := by
    simpa using walkWeight_edge_bound x hx.2.1 C
  change walkWeight x C ≤ _
  linarith

/-- An odd closed walk obeys the odd-cycle inequality, counting every visit. -/
theorem tStable_closedWalk_odd_sum_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → ℝ) (hx : x ∈ TPerfect.tStableSetPolytope G)
    {v : V} (C : G.Walk v v) (hodd : Odd C.length) :
    (C.support.tail.map x).sum ≤ ((C.length : ℝ) - 1) / 2 := by
  exact closed_odd_weight_bound G x hx C.length v C rfl hodd

end TPerfect.Internal
end
