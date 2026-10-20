/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.MarcusSupportHitsShortestCycles

/-! The odd-girth consequence of deleting a Marcus common transversal,
the source manuscript. -/

public section
open scoped Classical

namespace TPerfect.Internal

/-- Internal deletion helper: meeting every cycle at the current odd-girth
threshold excludes that length in the induced complement. -/
theorem oddGirthAtLeast_induce_compl_of_hits_cycles
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) (S : Set V)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1))
    (hhit : ∀ (v : V) (C : G.Walk v v),
      C.IsCycle → C.length = 2 * ℓ + 1 →
      (S ∩ {w | w ∈ C.support}).Nonempty) :
    TPerfect.OddGirthAtLeast (G.induce Sᶜ) (2 * ℓ + 3) := by
  classical
  intro v C hC hOdd
  let D := C.map (SimpleGraph.Embedding.induce Sᶜ).toHom
  have hD : D.IsCycle := hC.map Subtype.val_injective
  have hOddD : Odd D.length := by
    simpa only [D, SimpleGraph.Walk.length_map] using hOdd
  have hlo : 2 * ℓ + 1 ≤ C.length := by
    simpa only [D, SimpleGraph.Walk.length_map] using hodd _ D hD hOddD
  have hne : C.length ≠ 2 * ℓ + 1 := by
    intro hlen
    have hlenD : D.length = 2 * ℓ + 1 := by
      simpa only [D, SimpleGraph.Walk.length_map] using hlen
    obtain ⟨w, hwS, hwD⟩ := hhit _ D hD hlenD
    change w ∈ (C.map (SimpleGraph.Embedding.induce Sᶜ).toHom).support at hwD
    rw [SimpleGraph.Walk.support_map] at hwD
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hwD
    subst w
    exact u.property hwS
  obtain ⟨k, hk⟩ := hOdd
  omega

/-- The stable common transversal produced by Marcus raises odd girth after
deletion. This proves only the odd-girth consequence. -/
theorem marcus_exists_stable_set_oddGirthAtLeast_delete
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    (hperfect : TPerfect.IsTPerfect G)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1))
    (hshortest : ∃ (v : V) (C : G.Walk v v),
      C.IsCycle ∧ C.length = 2 * ℓ + 1) :
    ∃ S : Set V, G.IsIndepSet S ∧
      (∀ (v : V) (C : G.Walk v v),
        C.IsCycle → C.length = 2 * ℓ + 1 →
        (S ∩ {w | w ∈ C.support}).Nonempty) ∧
      TPerfect.OddGirthAtLeast (G.induce Sᶜ) (2 * ℓ + 3) := by
  classical
  obtain ⟨_, 𝒮, lam, _, _, _, _, _, _, S, _, hS, hhit⟩ :=
    marcus_support_hits_all_shortest_cycles G ℓ hperfect hodd hshortest
  exact ⟨S, hS, hhit, oddGirthAtLeast_induce_compl_of_hits_cycles G ℓ S hodd hhit⟩

end TPerfect.Internal
