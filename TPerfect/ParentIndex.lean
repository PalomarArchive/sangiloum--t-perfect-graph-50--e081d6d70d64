module
public import TPerfect.GradingParentIndexExistsUnique

@[expose] public section
namespace TPerfect

noncomputable def parentIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hp : is_plain G B C q hs z) : Fin L.length :=
  Classical.choose (parent_index_existsUnique G B C q hs L z hp).exists

end TPerfect
end
