module
public import TPerfect.GradingPlain
public import TPerfect.GradingListing
import TPerfect.Internal.GradingParentMinimum

public section
namespace TPerfect

theorem parent_index_existsUnique :
  ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (_hp : is_plain G B C q hs z),
    ∃! i : Fin L.length,
      G.Adj (L.enumeration i).val.val z.val ∧
      ∀ j : Fin L.length, G.Adj (L.enumeration j).val.val z.val → i ≤ j :=
by exact TPerfect.Internal.parent_index_existsUnique

end TPerfect
end
