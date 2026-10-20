module

public import TPerfect.StableSetPolytope

/-! Restriction of the stable-set polytope to an arbitrary induced subgraph. -/

public section
namespace TPerfect.Internal

open scoped Classical

/-- Restricting coordinates to any vertex set preserves stable-set-polytope membership. -/
theorem stableSetPolytope_induce_restrict
    {V : Type*} [Fintype V] (G : SimpleGraph V) (W : Set V)
    {y : V → ℝ} (hy : y ∈ stableSetPolytope G) :
    (fun w : W => y w.val) ∈ stableSetPolytope (G.induce W) := by
  classical
  let r : (V → ℝ) →ₗ[ℝ] (W → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  let A : Set (V → ℝ) :=
    {x | ∃ s : Set V, G.IsIndepSet s ∧ ∀ v, x v = if v ∈ s then 1 else 0}
  let B : Set (W → ℝ) :=
    {x | ∃ s : Set W, (G.induce W).IsIndepSet s ∧
      ∀ w, x w = if w ∈ s then 1 else 0}
  have hAB : r '' A ⊆ B := by
    rintro _ ⟨x, ⟨s, hs, hx⟩, rfl⟩
    refine ⟨Subtype.val ⁻¹' s, ?_, ?_⟩
    · intro u hu v hv huv hadj
      exact hs hu hv (fun h => huv (Subtype.ext h)) hadj
    · intro w
      exact hx w.val
  have hr : r y ∈ r '' convexHull ℝ A := ⟨y, hy, rfl⟩
  rw [r.image_convexHull] at hr
  exact convexHull_mono hAB hr

end TPerfect.Internal
