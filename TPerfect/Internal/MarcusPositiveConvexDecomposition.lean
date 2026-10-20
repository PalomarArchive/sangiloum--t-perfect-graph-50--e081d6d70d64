/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.MarcusConstantVector

/-! Positive stable-set decomposition in the Marcus lemma, the source manuscript. -/

public section
open scoped BigOperators Classical

namespace TPerfect.Internal

/-- The Marcus vector is a convex combination of stable-set incidence vectors,
with strictly positive coefficients on its finite, nonempty support. -/
theorem marcus_positive_convex_decomposition
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    (hperfect : TPerfect.IsTPerfect G)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1))
    (hshortest : ∃ (v : V) (C : G.Walk v v),
      C.IsCycle ∧ C.length = 2 * ℓ + 1) :
    let x : V → ℝ := fun _ => (ℓ : ℝ) / (2 * (ℓ : ℝ) + 1)
    ∃ (𝒮 : Finset (Set V)) (lam : Set V → ℝ),
      𝒮.Nonempty ∧
      (∀ S ∈ 𝒮, G.IsIndepSet S) ∧
      (∀ S ∈ 𝒮, 0 < lam S) ∧
      (∑ S ∈ 𝒮, lam S) = 1 ∧
      ∀ v, x v = ∑ S ∈ 𝒮, lam S * (if v ∈ S then (1 : ℝ) else 0) := by
  classical
  dsimp only
  let x : V → ℝ := fun _ => (ℓ : ℝ) / (2 * (ℓ : ℝ) + 1)
  have hx : x ∈ TPerfect.stableSetPolytope G := by
    rw [hperfect]
    exact (marcus_constant_vector_feasible G ℓ hperfect hodd hshortest).2.2.2
  change x ∈ convexHull ℝ {z | ∃ s : Set V, G.IsIndepSet s ∧
    ∀ v, z v = if v ∈ s then 1 else 0} at hx
  obtain ⟨ι, hι, z, w, hz, haff, hw, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx
  letI := hι
  have hz' : ∀ i, ∃ s : Set V, G.IsIndepSet s ∧
      ∀ v, z i v = if v ∈ s then 1 else 0 := fun i => hz ⟨i, rfl⟩
  choose S hS hinc using hz'
  have hinj : Function.Injective S := by
    intro i j hij
    apply haff.injective
    funext v
    rw [hinc i v, hinc j v, hij]
  let lam : Set V → ℝ := fun s => ∑ i, if S i = s then w i else 0
  have hlam (i : ι) : lam (S i) = w i := by
    simp only [lam, hinj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hne : (Finset.univ : Finset ι).Nonempty := by
    apply Finset.nonempty_of_sum_ne_zero (f := w)
    rw [hsum]
    exact one_ne_zero
  refine ⟨Finset.univ.image S, lam, hne.image S, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact hS i
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    rw [hlam]
    exact hw i
  · rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
    simpa only [hlam] using hsum
  · intro v
    rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
    have hv := congrFun heq v
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hinc, hlam] using hv.symm

end TPerfect.Internal
