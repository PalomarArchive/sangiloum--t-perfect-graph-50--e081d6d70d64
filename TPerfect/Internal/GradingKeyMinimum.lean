module
public import TPerfect.GradingKeyed
public import TPerfect.GradingListing
import TPerfect.Internal.GradingMinima
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingListingFacts
import Mathlib.Tactic

public section
namespace TPerfect.Internal

theorem key_index_existsUnique {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hk : is_keyed G B C q hs z) :
    ∃! i : Fin L.length,
      (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration i).val.val b) ∧
      ∀ j : Fin L.length,
        (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration j).val.val b) → i ≤ j := by
  classical
  apply Internal.grading_unique_minimum
  simp only [is_keyed, is_plain, not_forall, exists_prop, not_not] at hk
  obtain ⟨b, hb, hbz, v, hv, hbv⟩ := hk
  have ht := Internal.grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  change 6 ≤ internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ at ht
  have hd := ((max_internal_depth_characterization G C q hs.2.2.2 _).mp rfl).1
    ⟨z.val, Or.inl z.property.1⟩
  have hvd : internalDepth G C q hs.2.2.2 v < maxInternalDepth G C q hs.2.2.2 := by
    exact lt_of_le_of_lt hv (lt_of_lt_of_le (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 6) ht) (by decide : 0 < 3)) hd)
  refine ⟨L.enumeration.symm ⟨v, hvd⟩, b, hb, hbz, ?_⟩
  simpa only [Equiv.apply_symm_apply] using hbv.symm

end TPerfect.Internal
end
