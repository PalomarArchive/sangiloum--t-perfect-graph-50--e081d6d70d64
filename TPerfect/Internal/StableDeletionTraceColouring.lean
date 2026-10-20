/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.StableDeletionColouring

/-! Colouring loss along a verified ambient stable-deletion trace, implementing
the colour-counting step in the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Removing an independent ambient difference costs at most one colour. -/
theorem chromaticNumber_toNat_induce_le_add_one_of_diff_indep
    {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V)
    (hBA : B ⊆ A) (hS : G.IsIndepSet (A \ B)) :
    (G.induce A).chromaticNumber.toNat ≤ (G.induce B).chromaticNumber.toNat + 1 := by
  classical
  let S : Set A := {x | x.val ∉ B}
  have hS' : (G.induce A).IsIndepSet S := by
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy _ hxy
    have hxy' : G.Adj x.val y.val := hxy
    exact (G.isIndepSet_iff.mp hS) ⟨x.property, hx⟩ ⟨y.property, hy⟩ hxy'.ne hxy'
  let e : (G.induce A).induce Sᶜ ≃g G.induce B := {
    toFun := fun x => ⟨x.val.val, not_not.mp x.property⟩
    invFun := fun x => ⟨⟨x.val, hBA x.property⟩, not_not.mpr x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := by rfl }
  have he : ((G.induce A).induce Sᶜ).chromaticNumber =
      (G.induce B).chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)
  have hχ := chromaticNumber_toNat_le_induce_compl_add_one (G.induce A) S hS'
  rwa [he] at hχ

/-- A verified trace of `b` independent deletions loses at most `b` colours,
including empty stages and empty terminal vertex sets. -/
theorem chromaticNumber_toNat_le_of_stable_deletion_trace
    {V : Type*} [Fintype V] (G : SimpleGraph V) (b : ℕ) (W : ℕ → Set V)
    (hsub : ∀ i < b, W (i + 1) ⊆ W i)
    (hindep : ∀ i < b, G.IsIndepSet (W i \ W (i + 1))) :
    (G.induce (W 0)).chromaticNumber.toNat ≤
      (G.induce (W b)).chromaticNumber.toNat + b := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    have hχ := ih (fun i hi => hsub i (Nat.lt_trans hi (Nat.lt_succ_self b)))
      (fun i hi => hindep i (Nat.lt_trans hi (Nat.lt_succ_self b)))
    have hstep := chromaticNumber_toNat_induce_le_add_one_of_diff_indep G
      (W b) (W (b + 1)) (hsub b (Nat.lt_succ_self b))
      (hindep b (Nat.lt_succ_self b))
    calc
      (G.induce (W 0)).chromaticNumber.toNat ≤
          (G.induce (W b)).chromaticNumber.toNat + b := hχ
      _ ≤ ((G.induce (W (b + 1))).chromaticNumber.toNat + 1) + b :=
        Nat.add_le_add_right hstep b
      _ = (G.induce (W (b + 1))).chromaticNumber.toNat + (b + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 b]

end TPerfect.Internal
