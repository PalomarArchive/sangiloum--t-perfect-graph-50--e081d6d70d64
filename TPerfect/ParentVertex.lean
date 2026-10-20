module
public import TPerfect.ParentIndex

@[expose] public section
namespace TPerfect

noncomputable def parentVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hp : is_plain G B C q hs z) : ↥(C ∪ {q}) :=
  (L.enumeration (parentIndex G B C q hs L z hp)).val

end TPerfect
end
