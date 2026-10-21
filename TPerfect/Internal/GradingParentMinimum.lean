module
public import TPerfect.GradingPlain
public import TPerfect.GradingListing
import TPerfect.Internal.GradingMinima
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingListingFacts
import Mathlib.Tactic

public section
namespace TPerfect.Internal

theorem parent_index_existsUnique {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (_hp : is_plain G B C q hs z) :
    ∃! i : Fin L.length,
      G.Adj (L.enumeration i).val.val z.val ∧
      ∀ j : Fin L.length, G.Adj (L.enumeration j).val.val z.val → i ≤ j := by
  apply Internal.grading_unique_minimum
  let zU : ↥(C ∪ {q}) := ⟨z.val, Or.inl z.property.1⟩
  have ht : 6 ≤ internalDepth G C q hs.2.2.2 zU :=
    Internal.grading_far_internal_depth_ge_six G C q hs.2.2.2
      ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  have hd := ((max_internal_depth_characterization G C q hs.2.2.2 _).mp rfl).1 zU
  obtain ⟨v, hv, he⟩ := Internal.grading_predecessor (G.induce (C ∪ {q})) hs.2.2.2
    ⟨q, Or.inr (Set.mem_singleton q)⟩ zU (by change 0 < internalDepth G C q hs.2.2.2 zU; omega)
  have hvd : internalDepth G C q hs.2.2.2 v < maxInternalDepth G C q hs.2.2.2 := by
    change internalDepth G C q hs.2.2.2 v = internalDepth G C q hs.2.2.2 zU - 1 at he
    omega
  refine ⟨L.enumeration.symm ⟨v, hvd⟩, ?_⟩
  change G.Adj v.val z.val at hv
  simpa only [Equiv.apply_symm_apply] using hv


end TPerfect.Internal
end
