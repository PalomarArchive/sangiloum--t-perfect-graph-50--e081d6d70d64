module
public import TPerfect.GradingKeyed
public import TPerfect.GradingListing
import TPerfect.Internal.GradingKeyMinimum

public section
namespace TPerfect

theorem key_index_existsUnique :
  ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (_hk : is_keyed G B C q hs z),
    ∃! i : Fin L.length,
      (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration i).val.val b) ∧
      ∀ j : Fin L.length,
        (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration j).val.val b) → i ≤ j :=
by exact TPerfect.Internal.key_index_existsUnique

end TPerfect
end
