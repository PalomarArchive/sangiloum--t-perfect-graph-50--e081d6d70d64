/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.MarcusPositiveConvexDecomposition
public import TPerfect.Internal.MarcusCycleStableBound

/-! Positive-support saturation in the Marcus lemma, the source manuscript. -/

public section
open scoped BigOperators Classical

namespace TPerfect.Internal

private theorem sum_indicator_cycle_support {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : V} (C : G.Walk v v) (S : Set V) :
    (∑ w ∈ C.support.toFinset, if w ∈ S then (1 : ℝ) else 0) =
      ((S ∩ {w | w ∈ C.support}).ncard : ℝ) := by
  classical
  have hset : (↑(C.support.toFinset.filter (fun w => w ∈ S)) : Set V) =
      S ∩ {w | w ∈ C.support} := by
    ext w
    simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_comm
  rw [Finset.sum_boole, ← hset, Set.ncard_coe_finset]

/-- Every stable set in one positive decomposition of the Marcus vector saturates
all shortest cycles; one member therefore meets all those cycles simultaneously. -/
theorem marcus_support_hits_all_shortest_cycles
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    (hperfect : TPerfect.IsTPerfect G)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1))
    (hshortest : ∃ (v : V) (C : G.Walk v v),
      C.IsCycle ∧ C.length = 2 * ℓ + 1) :
    let x : V → ℝ := fun _ => (ℓ : ℝ) / (2 * (ℓ : ℝ) + 1)
    1 ≤ ℓ ∧
    ∃ (𝒮 : Finset (Set V)) (lam : Set V → ℝ),
      𝒮.Nonempty ∧
      (∀ S ∈ 𝒮, G.IsIndepSet S) ∧
      (∀ S ∈ 𝒮, 0 < lam S) ∧
      (∑ S ∈ 𝒮, lam S) = 1 ∧
      (∀ v, x v = ∑ S ∈ 𝒮, lam S * (if v ∈ S then (1 : ℝ) else 0)) ∧
      (∀ S ∈ 𝒮, ∀ (v : V) (C : G.Walk v v),
        C.IsCycle → C.length = 2 * ℓ + 1 →
        (S ∩ {w | w ∈ C.support}).ncard = ℓ) ∧
      ∃ S ∈ 𝒮, G.IsIndepSet S ∧
        ∀ (v : V) (C : G.Walk v v),
          C.IsCycle → C.length = 2 * ℓ + 1 →
          (S ∩ {w | w ∈ C.support}).Nonempty := by
  classical
  dsimp only
  obtain ⟨𝒮, lam, hnonempty, hindep, hpositive, hsum, hcoord⟩ :=
    marcus_positive_convex_decomposition G ℓ hperfect hodd hshortest
  dsimp only at hcoord
  have hpos : 1 ≤ ℓ := by
    obtain ⟨v, C, hC, hlen⟩ := hshortest
    have := hC.three_le_length
    omega
  have hsaturated : ∀ S ∈ 𝒮, ∀ (v : V) (C : G.Walk v v),
      C.IsCycle → C.length = 2 * ℓ + 1 →
      (S ∩ {w | w ∈ C.support}).ncard = ℓ := by
    intro S hS v C hC hlen
    have hOdd : Odd C.length := by
      rw [hlen]
      exact odd_two_mul_add_one ℓ
    have hcycle : (∑ _w ∈ C.support.toFinset,
        (ℓ : ℝ) / (2 * (ℓ : ℝ) + 1)) = (ℓ : ℝ) := by
      have h := ((marcus_constant_vector_feasible G ℓ hperfect hodd hshortest).2.2.1
        v C hC hOdd).1
      rw [h, hlen]
      push_cast
      have hd : (2 * (ℓ : ℝ) + 1) ≠ 0 := by positivity
      exact mul_div_cancel_right₀ (ℓ : ℝ) hd
    have havg : (∑ T ∈ 𝒮, lam T *
        ((T ∩ {w | w ∈ C.support}).ncard : ℝ)) = (ℓ : ℝ) := by
      calc
        _ = ∑ w ∈ C.support.toFinset, (ℓ : ℝ) / (2 * (ℓ : ℝ) + 1) := by
          symm
          calc
            _ = ∑ w ∈ C.support.toFinset,
                ∑ T ∈ 𝒮, lam T * (if w ∈ T then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl (fun w _ => hcoord w)
            _ = _ := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro T hT
              rw [← Finset.mul_sum, sum_indicator_cycle_support]
        _ = (ℓ : ℝ) := hcycle
    have hbound (T : Set V) (hT : T ∈ 𝒮) :
        ((T ∩ {w | w ∈ C.support}).ncard : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast marcus_cycle_stable_bound G ℓ C hC hlen T (hindep T hT)
    have he : (∑ T ∈ 𝒮, lam T * ((T ∩ {w | w ∈ C.support}).ncard : ℝ)) =
        ∑ T ∈ 𝒮, lam T * (ℓ : ℝ) := by
      rw [← Finset.sum_mul, hsum, one_mul, havg]
    have hpoint := (Finset.sum_eq_sum_iff_of_le
      (fun T hT => mul_le_mul_of_nonneg_left (hbound T hT) (hpositive T hT).le)).mp he
    have heq := mul_left_cancel₀ (ne_of_gt (hpositive S hS)) (hpoint S hS)
    exact_mod_cast heq
  refine ⟨hpos, 𝒮, lam, hnonempty, hindep, hpositive, hsum, hcoord, hsaturated, ?_⟩
  obtain ⟨S, hS⟩ := hnonempty
  refine ⟨S, hS, hindep S hS, ?_⟩
  intro v C hC hlen
  apply (Set.ncard_pos (s := S ∩ {w | w ∈ C.support})).mp
  rw [hsaturated S hS v C hC hlen]
  omega

end TPerfect.Internal
