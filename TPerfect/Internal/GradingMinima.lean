module
public import TPerfect.GradingKeyed
public import TPerfect.Internal.GradingListingFacts
import TPerfect.Internal.GradingFarLevels
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Generic predecessor and finite-minimum helpers for the grading gates. -/

@[expose] public section
namespace TPerfect.Internal
theorem grading_predecessor {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (q z : V)
    (ht : 0 < G.dist q z) : ∃ v, G.Adj v z ∧ G.dist q v = G.dist q z - 1 := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist z q
  cases p with
  | nil => simp at hp; simp at ht
  | @cons u w v h p =>
    refine ⟨w, h.symm, ?_⟩
    have hb := G.dist_le p
    have ha := h.diff_dist_adj (u := q)
    simp only [SimpleGraph.Walk.length_cons] at hp
    rw [SimpleGraph.dist_comm] at hp
    rw [SimpleGraph.dist_comm] at hb
    omega

theorem grading_unique_minimum {n : ℕ} (P : Fin n → Prop) (h : ∃ i, P i) :
    ∃! i, P i ∧ ∀ j, P j → i ≤ j := by
  classical
  let s := Finset.univ.filter P
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact hi⟩
  have hm : P (s.min' hs) := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hl : ∀ j, P j → s.min' hs ≤ j := by
    intro j hj
    exact Finset.min'_le s j (by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)
  exact ⟨s.min' hs, ⟨hm, hl⟩, fun j hj => le_antisymm (hj.2 _ hm) (hl _ hj.1)⟩

end TPerfect.Internal

end
