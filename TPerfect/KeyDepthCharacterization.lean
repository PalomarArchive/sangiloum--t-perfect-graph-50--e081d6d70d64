module
public import TPerfect.KeyDepth
public import TPerfect.KeyIndexCharacterization
import TPerfect.Internal.KeyDepthCharacterization

public section
namespace TPerfect

theorem key_depth_characterization :
  ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hk : is_keyed G B C q hs z) (r : ℕ),
    keyDepth G B C q hs L z hk = r ↔
      ∃ i : Fin L.length,
        ((∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration i).val.val b) ∧
          ∀ j : Fin L.length,
            (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration j).val.val b) → i ≤ j) ∧
        internalDepth G C q hs.2.2.2 (L.enumeration i).val = r :=
by exact TPerfect.Internal.key_depth_characterization

end TPerfect
end
