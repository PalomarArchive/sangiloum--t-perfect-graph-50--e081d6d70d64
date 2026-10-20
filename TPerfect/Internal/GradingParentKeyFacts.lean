module
public import TPerfect.KeyDepthCharacterization
public import TPerfect.KeyVertexCharacterization
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingListingFacts
import Mathlib.Tactic

public section
namespace TPerfect
variable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})

theorem key_witness_exists (hk : is_keyed G B C q hs z) :
    ∃ b ∈ B, G.Adj b z.val ∧ G.Adj (keyVertex G B C q hs L z hk).val b := by
  exact ((key_index_characterization G B C q hs L z hk _).mp rfl).1

theorem key_minimality (hk : is_keyed G B C q hs z)
    (i : Fin L.length) (hi : i < keyIndex G B C q hs L z hk)
    (b : V) (hb : b ∈ B) (hbz : G.Adj b z.val) :
    ¬ G.Adj (L.enumeration i).val.val b := by
  intro hib
  have hm := ((key_index_characterization G B C q hs L z hk _).mp rfl).2
    i ⟨b, hb, hbz, hib⟩
  exact (not_le_of_gt hi) hm

theorem key_depth_le (hk : is_keyed G B C q hs z) :
    keyDepth G B C q hs L z hk ≤
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 3 := by
  classical
  have hneg := hk
  simp only [is_keyed, is_plain, not_forall, exists_prop, not_not] at hneg
  obtain ⟨b, hb, hbz, v, hv, hbv⟩ := hneg
  have ht := Internal.grading_far_internal_depth_ge_six G C q hs.2.2.2
    ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
  change 6 ≤ internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ at ht
  have hd := ((max_internal_depth_characterization G C q hs.2.2.2 _).mp rfl).1
    ⟨z.val, Or.inl z.property.1⟩
  have hvd : internalDepth G C q hs.2.2.2 v < maxInternalDepth G C q hs.2.2.2 :=
    lt_of_le_of_lt hv (lt_of_lt_of_le
      (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 6) ht) (by decide : 0 < 3)) hd)
  let j := L.enumeration.symm ⟨v, hvd⟩
  have hj : (L.enumeration j).val = v := by simp only [j, Equiv.apply_symm_apply]
  have hm := ((key_index_characterization G B C q hs L z hk _).mp rfl).2
    j ⟨b, hb, hbz, by simpa only [hj] using hbv.symm⟩
  have hl := L.depth_monotone hm
  change internalDepth G C q hs.2.2.2 (L.enumeration (keyIndex G B C q hs L z hk)).val ≤ _
  exact le_trans hl (by simpa only [hj] using hv)


end TPerfect
end
