module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.Ring.Parity

/-! The odd closed walk principle from the source manuscript. -/

public section

namespace TPerfect.Internal

open SimpleGraph

private theorem exists_closed_subwalk_of_not_isPath {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : ¬ p.IsPath) :
    ∃ (x : V) (a : G.Walk u x) (b : G.Walk x x) (c : G.Walk x v),
      0 < b.length ∧ p = a.append (b.append c) := by
  classical
  induction p with
  | nil => exact (hp Walk.IsPath.nil).elim
  | @cons u v z h p ih =>
    by_cases hu : u ∈ p.support
    · obtain ⟨a, c, rfl⟩ := Walk.mem_support_iff_exists_append.mp hu
      exact ⟨u, .nil, .cons h a, c, by simp only [Walk.length_cons]; omega, rfl⟩
    · have hnp : ¬ p.IsPath := by
        intro hpath
        apply hp
        exact Walk.IsPath.mk' (by simpa only [Walk.support_cons, List.nodup_cons] using
          (And.intro hu hpath.support_nodup))
      obtain ⟨x, a, b, c, hb, he⟩ := ih hnp
      exact ⟨x, .cons h a, b, c, hb, by rw [he]; rfl⟩

/-- Every odd closed walk contains an odd cycle with no greater length. -/
theorem exists_odd_cycle_le_with_edges_subset_of_odd_closed_walk {V : Type*} [Fintype V]
    (G : SimpleGraph V) {v : V} (w : G.Walk v v) (hw : Odd w.length) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length ∧ c.edges ⊆ w.edges := by
  classical
  generalize hn : w.length = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    cases w with
    | nil => simp only [Walk.length_nil] at hw; exact (Nat.not_odd_zero hw).elim
    | @cons v u v h p =>
      by_cases hp : p.IsPath
      · refine ⟨v, .cons h p, ?_, hw, Nat.le_of_eq hn, List.Subset.refl _⟩
        apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        refine ⟨by simpa only [Walk.tail_cons, Walk.isPath_copy] using hp, ?_⟩
        have hlen : p.length ≠ 0 := fun hz => h.ne (Walk.eq_of_length_eq_zero hz).symm
        have hodd := Nat.odd_iff.mp hw
        simp only [Walk.length_cons] at hodd hn ⊢
        omega
      · obtain ⟨x, a, b, c, hb, he⟩ := exists_closed_subwalk_of_not_isPath p hp
        subst p
        have hn' : a.length + b.length + c.length + 1 = n := by
          simpa only [Walk.length_cons, Walk.length_append, Nat.add_assoc] using hn
        by_cases hbo : Odd b.length
        · obtain ⟨y, d, hd, hdo, hdl, hde⟩ := ih b.length (by omega) b hbo rfl
          refine ⟨y, d, hd, hdo, by omega, ?_⟩
          intro e he
          have heb := hde he
          simp only [Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inr (Or.inl heb))
        · let q := Walk.cons h (a.append c)
          have hqo : Odd q.length := by
            have ho := Nat.odd_iff.mp hw
            have hb' : b.length % 2 ≠ 1 := fun ht => hbo (Nat.odd_iff.mpr ht)
            simp only [Walk.length_cons, Walk.length_append] at ho ⊢
            apply Nat.odd_iff.mpr
            dsimp only [q]
            simp only [Walk.length_cons, Walk.length_append]
            omega
          have hql : q.length < n := by
            dsimp only [q]
            simp only [Walk.length_cons, Walk.length_append]
            omega
          obtain ⟨y, d, hd, hdo, hdl, hde⟩ := ih q.length hql q hqo rfl
          refine ⟨y, d, hd, hdo, hdl.trans (by omega), ?_⟩
          intro e he
          have heq := hde he
          simp only [q, Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append] at heq ⊢
          rcases heq with heq | heq | heq
          · exact Or.inl heq
          · exact Or.inr (Or.inl heq)
          · exact Or.inr (Or.inr (Or.inr heq))

/-- The length-bound consequence of the odd closed walk principle. -/
theorem exists_odd_cycle_le_of_odd_closed_walk {V : Type*} [Fintype V]
    (G : SimpleGraph V) {v : V} (w : G.Walk v v) (hw : Odd w.length) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length := by
  obtain ⟨u, c, hc, ho, hl, _⟩ :=
    exists_odd_cycle_le_with_edges_subset_of_odd_closed_walk G w hw
  exact ⟨u, c, hc, ho, hl⟩

end TPerfect.Internal
end
