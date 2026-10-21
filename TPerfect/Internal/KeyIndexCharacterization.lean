module
public import TPerfect.KeyIndex

public section
namespace TPerfect.Internal

theorem key_index_characterization {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hk : is_keyed G B C q hs z)
    (i : Fin L.length) :
    keyIndex G B C q hs L z hk = i ↔
      (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration i).val.val b) ∧
      ∀ j : Fin L.length,
        (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration j).val.val b) → i ≤ j := by
  have hc := Classical.choose_spec (key_index_existsUnique G B C q hs L z hk).exists
  constructor
  · intro hi
    subst i
    simpa only [keyIndex] using hc
  · intro hi
    exact (key_index_existsUnique G B C q hs L z hk).unique hc hi

end TPerfect.Internal
end
