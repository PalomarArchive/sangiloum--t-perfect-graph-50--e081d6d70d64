/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.MarcusOddGirthDeletion
public import TPerfect.Internal.InducedTPerfect

/-! The Marcus stable-set deletion lemma, the source manuscript. -/

public section
namespace TPerfect.Internal
open scoped Classical

/-- A single stable set meets all shortest odd cycles; deleting it preserves
t-perfection and raises odd girth by two. -/
theorem marcus
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    (hperfect : TPerfect.IsTPerfect G)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1))
    (hshortest : ∃ (v : V) (C : G.Walk v v),
      C.IsCycle ∧ C.length = 2 * ℓ + 1) :
    ∃ S : Set V, G.IsIndepSet S ∧
      (∀ (v : V) (C : G.Walk v v),
        C.IsCycle → C.length = 2 * ℓ + 1 →
        (S ∩ {w | w ∈ C.support}).Nonempty) ∧
      TPerfect.IsTPerfect (G.induce Sᶜ) ∧
      TPerfect.OddGirthAtLeast (G.induce Sᶜ) (2 * ℓ + 3) := by
  obtain ⟨S, hS, hhit, hraise⟩ :=
    marcus_exists_stable_set_oddGirthAtLeast_delete G ℓ hperfect hodd hshortest
  exact ⟨S, hS, hhit, isTPerfect_induce G Sᶜ hperfect, hraise⟩

end TPerfect.Internal
