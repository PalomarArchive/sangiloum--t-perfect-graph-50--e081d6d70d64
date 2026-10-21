/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.ClosedBall
public import TPerfect.OddGirthAtLeast
import TPerfect.Internal.BallOddGirthApplication

/-! The conditional radius-five numerical bound from the source manuscript. This does not define or identify the initial rope potential. -/

public section

namespace TPerfect.Internal

/-- Removing the ambient radius-five ball loses at most one colour at the
initial chromatic threshold. -/
theorem rope_initial_ball_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Cstar : Set V) (q1 : V)
    (hodd : TPerfect.OddGirthAtLeast G 15)
    (hχ : 12 ≤ (G.induce Cstar).chromaticNumber.toNat) :
    11 ≤ (G.induce (Cstar \ TPerfect.closedBall G q1 5)).chromaticNumber.toNat := by
  classical
  have hodd13 : TPerfect.OddGirthAtLeast G (2 * 5 + 3) := by
    intro v c hc ho
    exact (by norm_num : 2 * 5 + 3 ≤ 15).trans (hodd v c hc ho)
  have hthree : (3 : ℕ∞) ≤ (G.induce Cstar).chromaticNumber := by
    have hthreeNat : 3 ≤ (G.induce Cstar).chromaticNumber.toNat := by omega
    exact (ENat.natCast_le_natCast.mpr hthreeNat).trans (ENat.natCast_toNat_le_self _)
  have hsub :=
    (chromaticNumber_le_max_two_and_sub_one_le_of_oddGirthAtLeast
      G 5 Cstar q1 hodd13).2 hthree
  have hfarfin :
      (G.induce (Cstar \ TPerfect.closedBall G q1 5)).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) SimpleGraph.chromaticNumber_le_card
  have hnat := ENat.toNat_le_toNat hsub hfarfin
  rw [ENat.toNat_sub ENat.one_ne_top] at hnat
  simp only [ENat.toNat_one] at hnat
  omega

end TPerfect.Internal
end
