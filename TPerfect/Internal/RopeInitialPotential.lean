/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Potential
public import TPerfect.RopeSetting
public import TPerfect.ExtensionSetting
import TPerfect.Internal.RopeInitialSettings
import TPerfect.Internal.RopeInitialBallBound
import TPerfect.Internal.BallOddGirthApplication

/-! The initial rope potential, from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Choose the initial settings and obtain the full radius-five potential
inequality chain on the same component and anchor. -/
theorem rope_initial_potential {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V)
    (ho : TPerfect.OddGirthAtLeast G 15)
    (hχ : 23 ≤ (G.induce X).chromaticNumber.toNat) :
    ∃ Y : Set V, Y ⊆ X ∧
      (∃ CY : (G.induce X).ConnectedComponent, Subtype.val '' CY.supp = Y) ∧
      (G.induce Y).chromaticNumber = (G.induce X).chromaticNumber ∧
      ∃ o : Y, ∃ s : ℕ, ∃ Cstar Bstar : Set V, ∃ q1 : V,
        12 ≤ (G.induce Cstar).chromaticNumber.toNat ∧
        TPerfect.is_rope_setting G Y o s Cstar Bstar q1 ∧
        TPerfect.is_extension_setting G Bstar Cstar q1 ∧
        TPerfect.potential G Cstar q1 =
          (G.induce (Cstar \ TPerfect.closedBall G q1 5)).chromaticNumber ∧
        (G.induce Cstar).chromaticNumber - 1 ≤ TPerfect.potential G Cstar q1 ∧
        11 ≤ (G.induce Cstar).chromaticNumber - 1 ∧
        11 ≤ TPerfect.potential G Cstar q1 := by
  obtain ⟨Y, hYX, hCY, hYχ, o, s, Cstar, Bstar, q1, hCχ, hrope, hext⟩ :=
    rope_initial_settings G X ho hχ
  have hodd13 : TPerfect.OddGirthAtLeast G (2 * 5 + 3) := by
    intro v c hc hodd
    exact (by norm_num : 2 * 5 + 3 ≤ 15).trans (ho v c hc hodd)
  have hCχ12 : (12 : ℕ∞) ≤ (G.induce Cstar).chromaticNumber :=
    (ENat.natCast_le_natCast.mpr hCχ).trans (ENat.natCast_toNat_le_self _)
  have hCχ3 : (3 : ℕ∞) ≤ (G.induce Cstar).chromaticNumber :=
    (by norm_num : (3 : ℕ∞) ≤ 12).trans hCχ12
  have hsub :=
    (chromaticNumber_le_max_two_and_sub_one_le_of_oddGirthAtLeast
      G 5 Cstar q1 hodd13).2 hCχ3
  have hminus : (11 : ℕ∞) ≤ (G.induce Cstar).chromaticNumber - 1 := by
    calc
      (11 : ℕ∞) = (12 : ℕ∞) - 1 := (ENat.natCast_sub 12 1).symm
      _ ≤ (G.induce Cstar).chromaticNumber - 1 := tsub_le_tsub_right hCχ12 1
  have hfar := rope_initial_ball_bound G Cstar q1 ho hCχ
  have hpot : 11 ≤ TPerfect.potential G Cstar q1 :=
    (ENat.natCast_le_natCast.mpr hfar).trans (ENat.natCast_toNat_le_self _)
  exact ⟨Y, hYX, hCY, hYχ, o, s, Cstar, Bstar, q1,
    hCχ, hrope, hext, rfl, hsub, hminus, hpot⟩

end TPerfect.Internal
end
