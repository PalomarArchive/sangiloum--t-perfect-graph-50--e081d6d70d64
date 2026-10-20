module

public import TPerfect.OddWheel
public import TPerfect.IsTPerfect
import TPerfect.Internal.MarcusConstantVector

/-! A weighted separating inequality for odd wheels, the source manuscript. -/

public section
namespace TPerfect.Internal
open scoped BigOperators Classical

private theorem cyclic_indicator_sum_le (n k : ℕ) [NeZero n]
    (hn : n = 2 * k + 1) (a : Fin n → ℕ)
    (ha : ∀ i, a i + a (i + 1) ≤ 1) : (∑ i, a i) ≤ k := by
  have shift : (∑ i, a (i + 1)) = ∑ i, a i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) a
  have hb := Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => ha i)
  rw [Finset.sum_add_distrib, shift] at hb
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hb
  omega

private theorem wheel_successor_adj {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  apply SimpleGraph.cycleGraph_adj.mpr
  exact Or.inr (by abel)

private theorem independent_rim_sum_le {V : Type*} (G : SimpleGraph V)
    (n k : ℕ) [NeZero n] (hn : n = 2 * k + 1) (f : Fin n → V)
    (hadj : ∀ i, G.Adj (f i) (f (i + 1))) (S : Set V)
    (hS : G.IsIndepSet S) :
    (∑ i : Fin n, if f i ∈ S then (1 : ℝ) else 0) ≤ k := by
  classical
  let a : Fin n → ℕ := fun i => if f i ∈ S then 1 else 0
  have ha : ∀ i, a i + a (i + 1) ≤ 1 := by
    intro i
    have hnot : ¬ (f i ∈ S ∧ f (i + 1) ∈ S) := by
      rintro ⟨hi, hj⟩
      exact hS hi hj (hadj i).ne (hadj i)
    dsimp only [a]
    split_ifs <;> simp_all
  have hb := cyclic_indicator_sum_le n k hn a ha
  have hcard : (Finset.univ.filter (fun i : Fin n => f i ∈ S)).card ≤ k := by
    simpa only [a, Finset.sum_boole] using hb
  rw [Finset.sum_boole]
  exact_mod_cast hcard

private theorem wheel_indicator_inequality {V : Type*} (G : SimpleGraph V)
    (n k : ℕ) [NeZero n] (hn : n = 2 * k + 1) (u : V) (f : Fin n → V)
    (hdistinct : ∀ i, u ≠ f i) (hspoke : ∀ i, G.Adj u (f i))
    (hrim : ∀ i, G.Adj (f i) (f (i + 1)))
    (S : Set V) (hS : G.IsIndepSet S) :
    (k : ℝ) * (if u ∈ S then 1 else 0) +
      (∑ i : Fin n, if f i ∈ S then (1 : ℝ) else 0) ≤ k := by
  classical
  by_cases hu : u ∈ S
  · have hmiss (i : Fin n) : f i ∉ S := by
      intro hi
      exact hS hu hi (hdistinct i) (hspoke i)
    simp only [hu, hmiss, if_true, if_false, Finset.sum_const_zero,
      mul_one, add_zero, le_refl]
  · simp only [hu, if_false, mul_zero, zero_add]
    exact independent_rim_sum_le G n k hn f hrim S hS

/-- Every odd wheel has a feasible one-third vector outside its stable-set polytope. -/
theorem odd_wheel_not_tPerfect {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hw : TPerfect.is_odd_wheel G) : ¬ TPerfect.IsTPerfect G := by
  classical
  obtain ⟨n, hn, hodd, u, f, _, hdistinct, _, hedge⟩ := hw
  obtain ⟨k, hk⟩ := hodd.exists_bit1
  letI : NeZero n := ⟨by omega⟩
  have hspoke (i : Fin n) : G.Adj u (f i) :=
    (hedge u (f i)).mpr (Or.inl ⟨rfl, i, rfl⟩)
  have hrim (i : Fin n) : G.Adj (f i) (f (i + 1)) :=
    (hedge _ _).mpr (Or.inr (Or.inr ⟨i, i + 1, rfl, rfl, wheel_successor_adj hn i⟩))
  let F : (V → ℝ) → ℝ := fun x => (k : ℝ) * x u + ∑ i, x (f i)
  have hlinear : IsLinearMap ℝ F := by
    constructor
    · intro x y
      simp only [F, Pi.add_apply, Finset.sum_add_distrib]
      ring
    · intro c x
      simp only [F, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
  have hbound : ∀ x ∈ TPerfect.stableSetPolytope G, F x ≤ k := by
    have hgen : {x : V → ℝ | ∃ S : Set V, G.IsIndepSet S ∧
        ∀ v, x v = if v ∈ S then 1 else 0} ⊆ {x | F x ≤ k} := by
      rintro x ⟨S, hS, hx⟩
      change (k : ℝ) * x u + ∑ i, x (f i) ≤ k
      simp only [hx]
      exact wheel_indicator_inequality G n k hk u f hdistinct hspoke hrim S hS
    exact convexHull_min hgen (convex_halfSpace_le hlinear (k : ℝ))
  have hthree : TPerfect.OddGirthAtLeast G (2 * 1 + 1) := by
    intro v C hC _
    exact hC.three_le_length
  have hfeasible : (fun _ : V => (1 : ℝ) / 3) ∈ TPerfect.tStableSetPolytope G := by
    convert (marcus_constant_vector_feasible_of_oddGirthAtLeast G 1 hthree).2.2.2
      using 1
    norm_num
  intro hp
  have hstable : (fun _ : V => (1 : ℝ) / 3) ∈ TPerfect.stableSetPolytope G := by
    rw [hp]
    exact hfeasible
  have hb := hbound _ hstable
  dsimp only [F] at hb
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  have hkR : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
  nlinarith only [hb, hkR]

end TPerfect.Internal
end
