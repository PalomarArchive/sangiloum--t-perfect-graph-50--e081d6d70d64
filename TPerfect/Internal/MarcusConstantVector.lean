/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.OddGirthAtLeast
public import TPerfect.IsTPerfect

/-! Constant-vector feasibility in the Marcus lemma, the source manuscript. -/

public section
open scoped BigOperators Classical

namespace TPerfect.Internal

private theorem cycle_support_card {V : Type*} (G : SimpleGraph V) {v : V}
    (C : G.Walk v v) (hC : C.IsCycle) : C.support.toFinset.card = C.length := by
  have ht : C.support.toFinset = C.support.tail.toFinset := by
    rw [← C.cons_tail_support, List.toFinset_cons]
    exact Finset.insert_eq_of_mem
      (List.mem_toFinset.mpr (C.end_mem_tail_support hC.not_nil))
  rw [ht, List.toFinset_card_of_nodup hC.support_nodup,
    List.length_tail, C.length_support]
  omega

private theorem constant_cycle_inequality (ℓ n : ℕ) (h : 2 * ℓ + 1 ≤ n) :
    (ℓ : ℝ) * n / (2 * ℓ + 1) ≤ (n - 1 : ℝ) / 2 ∧
      ((ℓ : ℝ) * n / (2 * ℓ + 1) = (n - 1 : ℝ) / 2 ↔ n = 2 * ℓ + 1) := by
  have hd : (0 : ℝ) < 2 * ℓ + 1 := by positivity
  have hn : (2 * ℓ + 1 : ℝ) ≤ n := by exact_mod_cast h
  constructor
  · apply (div_le_iff₀ hd).mpr
    nlinarith only [hn]
  · constructor
    · intro he
      have he' := (div_eq_iff (ne_of_gt hd)).mp he
      have : (n : ℝ) = 2 * ℓ + 1 := by nlinarith only [he']
      exact_mod_cast this
    · intro he
      subst n
      push_cast
      field_simp
      ring

/-- The Marcus vector satisfies every constraint, with equality on precisely the
odd cycles at the specified odd-girth threshold. -/
theorem marcus_constant_vector_feasible_of_oddGirthAtLeast
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1)) :
    let x : V → ℝ := fun _ => (ℓ : ℝ) / (2 * (ℓ : ℝ) + 1)
    (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
    (∀ u v, G.Adj u v → x u + x v < 1) ∧
    (∀ v (C : G.Walk v v), C.IsCycle → Odd C.length →
      (∑ w ∈ C.support.toFinset, x w) =
        (ℓ : ℝ) * (C.length : ℝ) / (2 * (ℓ : ℝ) + 1) ∧
      (∑ w ∈ C.support.toFinset, x w) ≤ ((C.length : ℝ) - 1) / 2 ∧
      ((∑ w ∈ C.support.toFinset, x w) = ((C.length : ℝ) - 1) / 2 ↔
        C.length = 2 * ℓ + 1)) ∧
    x ∈ TPerfect.tStableSetPolytope G := by
  dsimp only
  have hd : (0 : ℝ) < 2 * ℓ + 1 := by positivity
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hb (_v : V) : 0 ≤ (ℓ : ℝ) / (2 * ℓ + 1) ∧
      (ℓ : ℝ) / (2 * ℓ + 1) ≤ 1 := by
    refine ⟨div_nonneg hl hd.le, (div_le_iff₀ hd).mpr ?_⟩
    linarith only [hl]
  have he (u v : V) (_ : G.Adj u v) :
      (ℓ : ℝ) / (2 * ℓ + 1) + (ℓ : ℝ) / (2 * ℓ + 1) < 1 := by
    rw [← add_div]
    apply (div_lt_iff₀ hd).mpr
    linarith only
  have hc (v : V) (C : G.Walk v v) (hC : C.IsCycle) (ho : Odd C.length) :
      (∑ _w ∈ C.support.toFinset, (ℓ : ℝ) / (2 * ℓ + 1)) =
          (ℓ : ℝ) * C.length / (2 * ℓ + 1) ∧
      (∑ _w ∈ C.support.toFinset, (ℓ : ℝ) / (2 * ℓ + 1)) ≤
          ((C.length : ℝ) - 1) / 2 ∧
      ((∑ _w ∈ C.support.toFinset, (ℓ : ℝ) / (2 * ℓ + 1)) =
          ((C.length : ℝ) - 1) / 2 ↔ C.length = 2 * ℓ + 1) := by
    have hsum : (∑ _w ∈ C.support.toFinset, (ℓ : ℝ) / (2 * ℓ + 1)) =
        (ℓ : ℝ) * C.length / (2 * ℓ + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, cycle_support_card G C hC]
      ring
    rw [hsum]
    exact ⟨rfl, constant_cycle_inequality ℓ C.length (hodd v C hC ho)⟩
  refine ⟨hb, he, hc, hb, ?_, ?_⟩
  · intro u v huv
    exact (he u v huv).le
  · intro v C hC ho
    exact (hc v C hC ho).2.1

set_option linter.unusedVariables false in
/-- The feasibility step under the full source context of the Marcus lemma.
T-perfection and odd-girth attainment are retained for the subsequent steps. -/
theorem marcus_constant_vector_feasible
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    (hperfect : TPerfect.IsTPerfect G)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1))
    (hshortest : ∃ (v : V) (C : G.Walk v v),
      C.IsCycle ∧ C.length = 2 * ℓ + 1) :
    let x : V → ℝ := fun _ => (ℓ : ℝ) / (2 * (ℓ : ℝ) + 1)
    (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧
    (∀ u v, G.Adj u v → x u + x v < 1) ∧
    (∀ v (C : G.Walk v v), C.IsCycle → Odd C.length →
      (∑ w ∈ C.support.toFinset, x w) =
        (ℓ : ℝ) * (C.length : ℝ) / (2 * (ℓ : ℝ) + 1) ∧
      (∑ w ∈ C.support.toFinset, x w) ≤ ((C.length : ℝ) - 1) / 2 ∧
      ((∑ w ∈ C.support.toFinset, x w) = ((C.length : ℝ) - 1) / 2 ↔
        C.length = 2 * ℓ + 1)) ∧
    x ∈ TPerfect.tStableSetPolytope G := by
  exact marcus_constant_vector_feasible_of_oddGirthAtLeast G ℓ hodd

end TPerfect.Internal
