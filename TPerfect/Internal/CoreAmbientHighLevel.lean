/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.CoreComponentChoice
public import TPerfect.Internal.CoreHighLevel
public import TPerfect.Internal.CoreLevelChromatic

/-! A large ambient sphere in the proof of the core proposition,
the source manuscript. -/

public section
open scoped Classical

namespace TPerfect.Internal

/-- The component and halving choices yield a sufficiently late ambient
sphere with chromatic number at least twenty-three. -/
theorem core_ambient_high_level {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hodd : TPerfect.OddGirthAtLeast G 15)
    (hchi : 45 ≤ G.chromaticNumber.toNat) :
    ∃ (v : V) (t : ℕ), 7 ≤ t ∧
      23 ≤ (G.induce {x : V | G.edist v x = (t : ℕ∞)}).chromaticNumber.toNat := by
  obtain ⟨C, v, hconn, _, hchiC, hoddC⟩ := core_component_choice G hodd hchi
  obtain ⟨t, ht, hlevel⟩ := core_high_level C.toSimpleGraph hconn hoddC hchiC v
  refine ⟨v.val, t, ht, ?_⟩
  rw [← core_level_chromatic_eq_ambient G C v t]
  exact hlevel

end TPerfect.Internal
end
