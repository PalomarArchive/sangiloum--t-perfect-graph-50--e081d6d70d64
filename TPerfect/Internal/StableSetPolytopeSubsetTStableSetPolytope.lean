/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.StableSetPolytope
public import TPerfect.TStableSetPolytope
import TPerfect.Internal.MarcusCycleStableBound

/-! The inclusion STAB(G) ⊆ TSTAB(G), the source manuscript. -/

public section
open scoped BigOperators Classical
namespace TPerfect.Internal

/-- The coordinate, edge and odd-cycle inequalities define a convex set. -/
theorem convex_tStableSetPolytope {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Convex ℝ (tStableSetPolytope G) := by
  intro x hx y hy a b ha hb hab
  change (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ _ at hx
  change (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧ _ at hy
  change (∀ v, 0 ≤ a * x v + b * y v ∧ a * x v + b * y v ≤ 1) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    constructor
    · exact add_nonneg (mul_nonneg ha (hx.1 v).1) (mul_nonneg hb (hy.1 v).1)
    · have h := add_le_add (mul_le_mul_of_nonneg_left (hx.1 v).2 ha)
        (mul_le_mul_of_nonneg_left (hy.1 v).2 hb)
      simpa only [mul_one, hab] using h
  · intro u v huv
    have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 u v huv) ha)
      (mul_le_mul_of_nonneg_left (hy.2.1 u v huv) hb)
    change a * x u + b * y u + (a * x v + b * y v) ≤ 1
    linarith only [h, hab]
  · intro v C hC hodd
    have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 v C hC hodd) ha)
      (mul_le_mul_of_nonneg_left (hy.2.2 v C hC hodd) hb)
    change (∑ w ∈ C.support.toFinset, (a * x w + b * y w)) ≤ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      _ ≤ a * (((C.length : ℝ) - 1) / 2) + b * (((C.length : ℝ) - 1) / 2) := h
      _ = ((C.length : ℝ) - 1) / 2 := by rw [← add_mul, hab, one_mul]

/-- Every point of the stable-set polytope satisfies the TSTAB inequalities. -/
theorem stableSetPolytope_subset_tStableSetPolytope
    {V : Type*} [Fintype V] (G : SimpleGraph V) {x : V → ℝ}
    (hx : x ∈ stableSetPolytope G) : x ∈ tStableSetPolytope G := by
  classical
  apply convexHull_min (t := tStableSetPolytope G) ?_ (convex_tStableSetPolytope G) hx
  rintro z ⟨S, hS, hinc⟩
  change (∀ v, 0 ≤ z v ∧ z v ≤ 1) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [hinc v]
    split_ifs <;> norm_num
  · intro u v huv
    rw [hinc u, hinc v]
    by_cases hu : u ∈ S
    · have hv : v ∉ S := fun hv => hS hu hv huv.ne huv
      simp only [ite_eq_left hu, ite_eq_right hv, add_zero, le_refl]
    · rw [ite_eq_right hu, zero_add]
      split_ifs <;> norm_num
  · intro v C hC hodd
    obtain ⟨ℓ, hlen⟩ := hodd
    have hlen' : C.length = 2 * ℓ + 1 := by omega
    have hbound := marcus_cycle_stable_bound G ℓ C hC hlen' S hS
    have hset : (↑(C.support.toFinset.filter (fun w => w ∈ S)) : Set V) =
        S ∩ {w | w ∈ C.support} := by
      ext w
      simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_comm
    simp_rw [hinc]
    rw [Finset.sum_boole, ← Set.ncard_coe_finset, hset]
    have hreal : ((S ∩ {w | w ∈ C.support}).ncard : ℝ) ≤ (ℓ : ℝ) :=
      Nat.cast_le.mpr hbound
    rw [hlen', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith only [hreal]

end TPerfect.Internal
