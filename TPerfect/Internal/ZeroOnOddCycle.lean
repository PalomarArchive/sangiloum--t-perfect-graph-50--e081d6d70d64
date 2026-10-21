module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! A zero coordinate sharpens the edge bounds on an odd cycle to its odd-cycle bound. -/

public section
namespace TPerfect.Internal
open scoped Classical

private theorem zero_root_cycle_sum_bound
    {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (hedge : ∀ u w, G.Adj u w → f u + f w ≤ 1)
    {v : V} (C : G.Walk v v) (hC : C.IsCycle)
    (k : ℕ) (hlen : C.length = 2 * k + 1) (hzero : f v = 0) :
    (∑ w ∈ C.support.toFinset, f w) ≤ (k : ℝ) := by
  classical
  have hsupp : C.support.toFinset = (Finset.range C.length).image C.getVert := by
    ext w
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hw
      obtain ⟨i, hiw, hi⟩ := C.mem_support_iff_exists_getVert.mp hw
      by_cases hil : i < C.length
      · exact ⟨i, hil, hiw⟩
      · have hie : i = C.length := by omega
        refine ⟨0, by omega, ?_⟩
        simpa only [hie, C.getVert_length, C.getVert_zero] using hiw
    · rintro ⟨i, hi, rfl⟩
      exact C.mem_support_iff_exists_getVert.mpr ⟨i, rfl, Nat.le_of_lt hi⟩
  rw [hsupp, Finset.sum_image]
  · have hpartial : ∀ j : ℕ, 2 * j + 1 ≤ C.length →
        (∑ i ∈ Finset.range (2 * j + 1), f (C.getVert i)) ≤ (j : ℝ) := by
      intro j
      induction j with
      | zero => simp only [mul_zero, zero_add, Finset.sum_range_one, C.getVert_zero,
          hzero, Nat.cast_zero, le_refl, implies_true]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hp := hedge _ _ (C.adj_getVert_succ (i := 2 * j + 1) (by omega))
        rw [show 2 * j.succ + 1 = (2 * j + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
        linarith only [hprev, hp]
    simpa only [hlen] using hpartial k (by omega)
  · intro a ha b hb hab
    exact hC.getVert_injOn' (by have := Finset.mem_range.mp ha; simp only [Set.mem_ofPred_eq]; omega)
      (by have := Finset.mem_range.mp hb; simp only [Set.mem_ofPred_eq]; omega) hab

/-- The edge inequalities imply the odd-cycle inequality if one cycle coordinate is zero. -/
theorem odd_cycle_sum_le_of_zero
    {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (hedge : ∀ u w, G.Adj u w → f u + f w ≤ 1)
    {v : V} (C : G.Walk v v) (hC : C.IsCycle) (hodd : Odd C.length)
    {z : V} (hz : z ∈ C.support) (hzero : f z = 0) :
    (∑ w ∈ C.support.toFinset, f w) ≤ ((C.length : ℝ) - 1) / 2 := by
  classical
  let D := C.rotate z hz
  have hD : D.IsCycle := hC.rotate hz
  have hlen : D.length = C.length := by
    have h := (C.support_rotate z hz).perm.length_eq
    simp only [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel] at h
    exact h
  have hsupp : D.support.toFinset = C.support.toFinset := by
    ext w
    simp only [List.mem_toFinset]
    exact C.mem_support_rotate_iff z hz
  obtain ⟨k, hk⟩ := hodd
  have hbound := zero_root_cycle_sum_bound G f hedge D hD k (by omega) hzero
  rw [hsupp] at hbound
  have hcast : (C.length : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  rw [hcast]
  linarith only [hbound]

end TPerfect.Internal
