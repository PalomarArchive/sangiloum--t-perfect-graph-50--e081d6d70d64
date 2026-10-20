/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.ReduceBoundedIteration
public import TPerfect.Internal.StableDeletionTraceColouring

/-! Reduction to odd girth at least fifteen, the source manuscript. -/

public section
namespace TPerfect.Internal
open scoped Classical

/-- The terminal graph of a bounded stable-deletion trace retains all but at
most `b` colours. -/
theorem reduce_oddGirthAtLeast
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ b : ℕ)
    (hperfect : TPerfect.IsTPerfect G)
    (hodd : TPerfect.OddGirthAtLeast G (2 * ℓ + 1)) :
    ∃ W : Set V,
      TPerfect.OddGirthAtLeast (G.induce W) (2 * (ℓ + b) + 1) ∧
      G.chromaticNumber.toNat - b ≤ (G.induce W).chromaticNumber.toNat := by
  obtain ⟨W, hzero, hsteps, hlast⟩ :=
    reduce_bounded_iteration G ℓ b hperfect hodd
  have htrace := chromaticNumber_toNat_le_of_stable_deletion_trace G b W
    (fun i hi => (hsteps i hi).1) (fun i hi => (hsteps i hi).2)
  have hiso : G.chromaticNumber = (G.induce Set.univ).chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom G.induceUnivIso.symm.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom G.induceUnivIso.toHom)
  have hχ : G.chromaticNumber.toNat ≤
      (G.induce (W b)).chromaticNumber.toNat + b := by
    rw [hiso, ← hzero]
    exact htrace
  exact ⟨W b, hlast, Nat.sub_le_iff_le_add.mpr hχ⟩

/-- The two source bounds in the reduction corollary. -/
theorem reduce
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hperfect : TPerfect.IsTPerfect G) :
    (∃ W : Set V, TPerfect.OddGirthAtLeast (G.induce W) 15 ∧
      G.chromaticNumber.toNat - 6 ≤ (G.induce W).chromaticNumber.toNat) ∧
    (G.CliqueFree 3 → ∃ W : Set V,
      TPerfect.OddGirthAtLeast (G.induce W) 15 ∧
      G.chromaticNumber.toNat - 5 ≤ (G.induce W).chromaticNumber.toNat) := by
  have hodd3 : TPerfect.OddGirthAtLeast G (2 * 1 + 1) := by
    intro v C hC hOdd
    exact hC.three_le_length
  constructor
  · simpa only [show 2 * (1 + 6) + 1 = 15 by decide] using
      reduce_oddGirthAtLeast G 1 6 hperfect hodd3
  · intro htriangle
    have hodd5 : TPerfect.OddGirthAtLeast G (2 * 2 + 1) := by
      have hgap : TPerfect.OddGirthAtLeast G (2 * 1 + 3) :=
        ReduceIteration.gap G 1 hodd3 (by
          intro he
          obtain ⟨s, hs⟩ := G.is3Clique_iff_exists_cycle_length_three.mpr he
          exact htriangle s hs)
      simpa only [show 2 * 1 + 3 = 2 * 2 + 1 by decide] using hgap
    simpa only [show 2 * (2 + 5) + 1 = 15 by decide] using
      reduce_oddGirthAtLeast G 2 5 hperfect hodd5

end TPerfect.Internal
