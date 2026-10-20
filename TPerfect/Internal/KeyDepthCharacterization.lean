module
public import TPerfect.KeyDepth
public import TPerfect.KeyIndexCharacterization

public section
namespace TPerfect.Internal

theorem key_depth_characterization {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hk : is_keyed G B C q hs z) (r : ℕ) :
    keyDepth G B C q hs L z hk = r ↔
      ∃ i : Fin L.length,
        ((∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration i).val.val b) ∧
          ∀ j : Fin L.length,
            (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration j).val.val b) → i ≤ j) ∧
        internalDepth G C q hs.2.2.2 (L.enumeration i).val = r := by
  constructor
  · intro hr
    exact ⟨keyIndex G B C q hs L z hk,
      (TPerfect.key_index_characterization G B C q hs L z hk _).mp rfl, hr⟩
  · rintro ⟨i, hi, hr⟩
    have he := (TPerfect.key_index_characterization G B C q hs L z hk i).mpr hi
    simpa only [keyDepth, keyVertex, he] using hr

end TPerfect.Internal
end
