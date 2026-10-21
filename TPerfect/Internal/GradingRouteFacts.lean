module
public import TPerfect.GradingRouteParity
public import TPerfect.KeyDepthCharacterization
import TPerfect.Internal.GradingParentDepth
import TPerfect.Internal.GradingFarLevels
import Lean.Elab.Tactic.Omega

/-! Exact length and parity formulas for every permitted fixed route choice. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal

variable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})

theorem grading_route_length_plain (hp : is_plain G B C q hs z) :
    (gradingRoute G B C q hs L W P z).length =
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ := by
  classical
  have ht : 6 ≤ internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ :=
    grading_far_internal_depth_ge_six G C q hs.2.2.2
      ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  have hmap := SimpleGraph.Walk.length_map
    (SimpleGraph.Embedding.induce (C ∪ {q}) : (G.induce (C ∪ {q})) ↪g G).toHom
    (P.1 z hp).val
  have hlen : (gradingRoute G B C q hs L W P z).length =
      (P.1 z hp).val.length + 1 := by
    simpa [gradingRoute, hp] using congrArg (fun n : ℕ => n + 1) hmap
  rw [hlen, (P.1 z hp).property.2,
    (grading_plain_parent_depth_and_no_earlier_neighbor G B C q hs L z hp).2.1]
  omega

theorem grading_route_length_keyed (hk : is_keyed G B C q hs z) :
    (gradingRoute G B C q hs L W P z).length = keyDepth G B C q hs L z hk + 2 := by
  classical
  have hnp : ¬ is_plain G B C q hs z := hk
  have hmap := SimpleGraph.Walk.length_map
    (SimpleGraph.Embedding.induce (C ∪ {q}) : (G.induce (C ∪ {q})) ↪g G).toHom
    (P.2 z hk).val
  have hlen : (gradingRoute G B C q hs L W P z).length =
      (P.2 z hk).val.length + 2 := by
    simpa [gradingRoute, hnp, keyedRoutePrefix, Nat.add_assoc] using
      congrArg (fun n : ℕ => n + 2) hmap
  rw [hlen, (P.2 z hk).property.2]
  rfl

theorem grading_route_parity_plain (hp : is_plain G B C q hs z) :
    (gradingRouteParity G B C q hs L W P z).val =
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ % 2 := by
  change (gradingRoute G B C q hs L W P z).length % 2 = _
  rw [grading_route_length_plain G B C q hs L W P z hp]

theorem grading_route_parity_keyed (hk : is_keyed G B C q hs z) :
    (gradingRouteParity G B C q hs L W P z).val = keyDepth G B C q hs L z hk % 2 := by
  change (gradingRoute G B C q hs L W P z).length % 2 = _
  rw [grading_route_length_keyed G B C q hs L W P z hk, Nat.add_mod]
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_mod]

end TPerfect.Internal
end
