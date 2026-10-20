module
public import TPerfect.GradingRouteParity
public import TPerfect.KeyDepthCharacterization
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingParentKeyFacts
import Lean.Elab.Tactic.Omega

/-! Numerical classification of adjacent plain/keyed vertices, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Equal route parity classifies the possible gap between plain depth and keyed depth. -/
theorem mixed_plain_keyed_classification {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (x y : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hx : is_plain G B C q hs x) (hy : is_keyed G B C q hs y)
    (hxy : G.Adj x.val y.val)
    (hparity : gradingRouteParity G B C q hs L W P x =
      gradingRouteParity G B C q hs L W P y) :
    let t := internalDepth G C q hs.2.2.2 ⟨x.val, Or.inl x.property.1⟩
    let r := keyDepth G B C q hs L y hy
    r + 2 ≤ t ∧ r % 2 = t % 2 ∧ (r + 2 = t ∨ r + 4 ≤ t) := by
  dsimp only
  have hkey := key_depth_le G B C q hs L y hy
  have hfar := grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨y.val, y.property.1, not_le.mpr y.property.2⟩
  change 6 ≤ internalDepth G C q hs.2.2.2 ⟨y.val, Or.inl y.property.1⟩ at hfar
  have hadj := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
    ⟨x.val, Or.inl x.property.1⟩ ⟨y.val, Or.inl y.property.1⟩ hxy
  have hdepth := Nat.dist_tri_right
    (internalDepth G C q hs.2.2.2 ⟨x.val, Or.inl x.property.1⟩)
    (internalDepth G C q hs.2.2.2 ⟨y.val, Or.inl y.property.1⟩)
  have hresidue := congrArg Fin.val hparity
  rw [grading_route_parity_plain G B C q hs L W P x hx,
    grading_route_parity_keyed G B C q hs L W P y hy] at hresidue
  have hbound : keyDepth G B C q hs L y hy + 2 ≤
      internalDepth G C q hs.2.2.2 ⟨x.val, Or.inl x.property.1⟩ := by
    omega
  refine ⟨hbound, hresidue.symm, ?_⟩
  omega

end TPerfect.Internal
end
