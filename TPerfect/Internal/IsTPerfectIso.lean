module

public import TPerfect.IsTPerfect

/-! Coordinate transport under graph isomorphism, for the relabeling operation
in the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- Pulling back coordinates along an isomorphism preserves stable-set hulls. -/
theorem stableSetPolytope_iso_pullback
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {x : W → ℝ} (hx : x ∈ stableSetPolytope H) :
    (fun v => x (e v)) ∈ stableSetPolytope G := by
  classical
  let r : (W → ℝ) →ₗ[ℝ] (V → ℝ) := LinearMap.funLeft ℝ ℝ e
  let A : Set (W → ℝ) :=
    {y | ∃ s : Set W, H.IsIndepSet s ∧ ∀ w, y w = if w ∈ s then 1 else 0}
  let B : Set (V → ℝ) :=
    {y | ∃ s : Set V, G.IsIndepSet s ∧ ∀ v, y v = if v ∈ s then 1 else 0}
  have hAB : r '' A ⊆ B := by
    rintro _ ⟨y, ⟨s, hs, hy⟩, rfl⟩
    refine ⟨e ⁻¹' s, ?_, ?_⟩
    · intro a ha b hb hab hadj
      exact hs ha hb (fun he => hab (e.injective he)) (e.toHom.map_adj hadj)
    · intro v
      exact hy (e v)
  have hr : r x ∈ r '' convexHull ℝ A := ⟨x, hx, rfl⟩
  rw [r.image_convexHull] at hr
  exact convexHull_mono hAB hr

/-- Pulling back coordinates preserves all t-stable-set inequalities. -/
theorem tStableSetPolytope_iso_pullback
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {x : W → ℝ} (hx : x ∈ tStableSetPolytope H) :
    (fun v => x (e v)) ∈ tStableSetPolytope G := by
  classical
  obtain ⟨hcoord, hedge, hcycle⟩ := hx
  refine ⟨fun v => hcoord (e v), fun a b hab => hedge _ _ (e.toHom.map_adj hab), ?_⟩
  intro v C hC hodd
  let D := C.map e.toHom
  have hD : D.IsCycle :=
    (Walk.map_isCycle_iff_of_injective e.injective).mpr hC
  have hlen : D.length = C.length := Walk.length_map _ _
  have hbound := hcycle _ D hD (by simpa only [hlen] using hodd)
  have hs : D.support.toFinset = C.support.toFinset.image e := by
    ext w
    simp only [D, Walk.support_map, List.mem_toFinset, List.mem_map, Finset.mem_image]
    rfl
  have hsum : (∑ w ∈ D.support.toFinset, x w) =
      ∑ z ∈ C.support.toFinset, x (e z) := by
    rw [hs, Finset.sum_image]
    intro a _ b _ he
    exact e.injective he
  rw [hsum, hlen] at hbound
  exact hbound

/-- T-perfection is unchanged by relabeling a finite simple graph. -/
theorem isTPerfect_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : TPerfect.IsTPerfect G) : TPerfect.IsTPerfect H := by
  classical
  change stableSetPolytope H = tStableSetPolytope H
  apply Set.Subset.antisymm
  · intro x hx
    have h := stableSetPolytope_iso_pullback e hx
    rw [show stableSetPolytope G = tStableSetPolytope G from hG] at h
    have h' := tStableSetPolytope_iso_pullback e.symm h
    simpa only [e.apply_symm_apply] using h'
  · intro x hx
    have h := tStableSetPolytope_iso_pullback e hx
    rw [← show stableSetPolytope G = tStableSetPolytope G from hG] at h
    have h' := stableSetPolytope_iso_pullback e.symm h
    simpa only [e.apply_symm_apply] using h'

end TPerfect.Internal
end
