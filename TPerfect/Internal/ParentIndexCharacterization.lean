module
public import TPerfect.ParentIndex

public section
namespace TPerfect.Internal

theorem parent_index_characterization {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hp : is_plain G B C q hs z)
    (i : Fin L.length) :
    parentIndex G B C q hs L z hp = i ↔
      G.Adj (L.enumeration i).val.val z.val ∧
      ∀ j : Fin L.length, G.Adj (L.enumeration j).val.val z.val → i ≤ j := by
  have hc := Classical.choose_spec (parent_index_existsUnique G B C q hs L z hp).exists
  change (G.Adj (L.enumeration (parentIndex G B C q hs L z hp)).val.val z.val ∧
    ∀ j, G.Adj (L.enumeration j).val.val z.val → parentIndex G B C q hs L z hp ≤ j) at hc
  constructor
  · intro hi
    simpa only [← hi] using hc
  · intro hi
    exact (parent_index_existsUnique G B C q hs L z hp).unique hc hi

end TPerfect.Internal
end
