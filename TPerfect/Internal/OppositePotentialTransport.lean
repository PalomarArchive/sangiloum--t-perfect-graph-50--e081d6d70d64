/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.Potential
import TPerfect.Internal.PrescribedParityConstruction

/-! Same-witness potential transport in the opposite extension proof,
the source manuscript. -/

public section
namespace TPerfect.Internal

/-- A retained connected component's chromatic lower bound transfers to the
retained set when the new anchor is the original anchor or its neighbour. -/
theorem opposite_potential_transport {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℤ) (D U : Set V) (w q' : V)
    (hDU : D ⊆ U) (hDfar : Disjoint D (closedBall G w 6))
    (hDchi : (c.toNat : ℕ∞) ≤ (G.induce D).chromaticNumber)
    (hanchor : q' = w ∨ G.Adj w q') :
    (c.toNat : ℕ∞) ≤ potential G U q' := by
  have hfar5 : Disjoint D (closedBall G q' 5) := by
    rcases hanchor with rfl | hww'
    · exact hDfar.mono_right (PrescribedParity.ball_mono (by decide : 5 ≤ 6))
    · exact PrescribedParity.far_move hww' hDfar
  have hretained : D ⊆ U \ closedBall G q' 5 := by
    intro x hx
    exact ⟨hDU hx, fun hball => Set.disjoint_left.mp hfar5 hx hball⟩
  exact hDchi.trans (PrescribedParity.potential_mono hretained)

end TPerfect.Internal
