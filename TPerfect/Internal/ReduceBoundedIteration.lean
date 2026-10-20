/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.Marcus

/-! Stable deletion sequences for the source manuscript. -/

public section
namespace TPerfect.Internal
open scoped Classical

namespace ReduceIteration

/-- Vertices retained after deleting a set from an induced graph. -/
@[expose] def retained {V : Type*} (W : Set V) (S : Set W) : Set V :=
  {v | ∃ hv : v ∈ W, (⟨v, hv⟩ : W) ∉ S}

/-- Flatten the two induced vertex subtypes. -/
noncomputable def nestedIso {V : Type*} (G : SimpleGraph V)
    (W : Set V) (S : Set W) :
    (G.induce W).induce Sᶜ ≃g G.induce (retained W S) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.choose⟩, x.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Odd-cycle thresholds are invariant under graph isomorphism. -/
theorem oddIso {V U : Type*} [Fintype V] [Fintype U]
    (G : SimpleGraph V) (H : SimpleGraph U) (e : G ≃g H) (n : ℕ)
    (h : TPerfect.OddGirthAtLeast G n) : TPerfect.OddGirthAtLeast H n := by
  intro u C hC hOdd
  have hD := hC.map (f := e.symm.toHom) e.symm.injective
  have hOddD : Odd (C.map e.symm.toHom).length := by
    simpa only [SimpleGraph.Walk.length_map] using hOdd
  simpa only [SimpleGraph.Walk.length_map] using h _ _ hD hOddD

/-- An absent odd length lets the threshold advance to the next odd integer. -/
theorem gap {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    (h : TPerfect.OddGirthAtLeast G (2 * ℓ + 1))
    (hn : ¬∃ (v : V) (C : G.Walk v v), C.IsCycle ∧ C.length = 2 * ℓ + 1) :
    TPerfect.OddGirthAtLeast G (2 * ℓ + 3) := by
  intro v C hC hOdd
  have hlo := h v C hC hOdd
  have hne : C.length ≠ 2 * ℓ + 1 := fun heq => hn ⟨v, C, hC, heq⟩
  obtain ⟨k, hk⟩ := hOdd
  omega

/-- The actual difference of retained vertex sets is the chosen stable deletion. -/
theorem stableDifference {V : Type*} (G : SimpleGraph V) (W : Set V)
    (S : Set W) (hS : (G.induce W).IsIndepSet S) :
    G.IsIndepSet (W \ retained W S) := by
  classical
  apply G.isIndepSet_iff.mpr
  intro x hx y hy hne hxy
  have hxS : (⟨x, hx.1⟩ : W) ∈ S := by
    by_contra hn
    exact hx.2 ⟨hx.1, hn⟩
  have hyS : (⟨y, hy.1⟩ : W) ∈ S := by
    by_contra hn
    exact hy.2 ⟨hy.1, hn⟩
  exact ((G.induce W).isIndepSet_iff.mp hS) hxS hyS
    (fun heq => hne (congrArg Subtype.val heq)) hxy

/-- One step keeps the same stable set supplied by Marcus, or deletes nothing. -/
theorem oneStep {V : Type*} [Fintype V] (G : SimpleGraph V)
    (W : Set V) (ℓ : ℕ) (hp : TPerfect.IsTPerfect G)
    (ho : TPerfect.OddGirthAtLeast (G.induce W) (2 * ℓ + 1)) :
    ∃ W' : Set V, W' ⊆ W ∧ G.IsIndepSet (W \ W') ∧
      TPerfect.OddGirthAtLeast (G.induce W') (2 * ℓ + 3) := by
  classical
  by_cases he : ∃ (v : W) (C : (G.induce W).Walk v v),
      C.IsCycle ∧ C.length = 2 * ℓ + 1
  · obtain ⟨S, hS, _, _, hraise⟩ := marcus (G.induce W) ℓ
      (isTPerfect_induce G W hp) ho he
    exact ⟨retained W S, fun _ hv => hv.choose, stableDifference G W S hS,
      oddIso _ _ (nestedIso G W S) _ hraise⟩
  · refine ⟨W, Set.Subset.rfl, ?_, gap _ _ ho he⟩
    apply G.isIndepSet_iff.mpr
    intro x hx
    exact False.elim (hx.2 hx.1)

/-- Prepending one actual stable deletion constructs the full finite trace. -/
theorem iterate {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hp : TPerfect.IsTPerfect G) (b : ℕ) :
    ∀ (A : Set V) (ℓ : ℕ), TPerfect.OddGirthAtLeast (G.induce A) (2 * ℓ + 1) →
    ∃ W : ℕ → Set V, W 0 = A ∧
      (∀ i, i < b → W (i + 1) ⊆ W i ∧ G.IsIndepSet (W i \ W (i + 1))) ∧
      TPerfect.OddGirthAtLeast (G.induce (W b)) (2 * (ℓ + b) + 1) := by
  induction b with
  | zero =>
    intro A ℓ ho
    exact ⟨fun _ => A, rfl, fun i hi => False.elim (Nat.not_lt_zero i hi),
      by simpa only [Nat.add_zero] using ho⟩
  | succ b ih =>
    intro A ℓ ho
    obtain ⟨A', hsub, hstable, hraise⟩ := oneStep G A ℓ hp ho
    have hraise' : TPerfect.OddGirthAtLeast (G.induce A') (2 * (ℓ + 1) + 1) := by
      convert hraise using 1
    obtain ⟨W, hzero, hsteps, hlast⟩ := ih A' (ℓ + 1) hraise'
    refine ⟨fun i => Nat.casesOn i A W, rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        change W 0 ⊆ A ∧ G.IsIndepSet (A \ W 0)
        rw [hzero]
        exact ⟨hsub, hstable⟩
      | succ i => exact hsteps i (by omega)
    · change TPerfect.OddGirthAtLeast (G.induce (W b)) (2 * (ℓ + (b + 1)) + 1)
      convert hlast using 1
      omega

end ReduceIteration

/-- At most `b` stable deletions raise an odd-girth threshold by `2 * b`.
Every stage records its actual stable vertex difference; empty stages are allowed. -/
theorem reduce_bounded_iteration
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ b : ℕ)
    (hperfect : TPerfect.IsTPerfect G)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1)) :
    ∃ W : ℕ → Set V, W 0 = Set.univ ∧
      (∀ i, i < b → W (i + 1) ⊆ W i ∧
        G.IsIndepSet (W i \ W (i + 1))) ∧
      TPerfect.OddGirthAtLeast (G.induce (W b)) (2 * (ℓ + b) + 1) := by
  exact ReduceIteration.iterate G hperfect b Set.univ ℓ
    (ReduceIteration.oddIso _ _ G.induceUnivIso.symm _ hodd)

end TPerfect.Internal
