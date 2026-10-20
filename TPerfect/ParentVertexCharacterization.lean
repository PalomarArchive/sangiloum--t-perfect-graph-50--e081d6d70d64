module
public import TPerfect.ParentVertex
public import TPerfect.ParentIndexCharacterization
import TPerfect.Internal.ParentVertexCharacterization

public section
namespace TPerfect

theorem parent_vertex_characterization :
  ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hp : is_plain G B C q hs z)
    (v : ↥(C ∪ {q})),
    parentVertex G B C q hs L z hp = v ↔
      ∃ i : Fin L.length, (G.Adj (L.enumeration i).val.val z.val ∧
      ∀ j : Fin L.length, G.Adj (L.enumeration j).val.val z.val → i ≤ j) ∧
        (L.enumeration i).val = v :=
by exact TPerfect.Internal.parent_vertex_characterization

end TPerfect
end
