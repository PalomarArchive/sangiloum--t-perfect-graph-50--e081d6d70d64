module
public import TPerfect.KeyVertexCharacterization

@[expose] public section
namespace TPerfect

def GradingKeyWitnesses {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2) : Type _ :=
  (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) →
    (hk : is_keyed G B C q hs z) →
      {b : V // b ∈ B ∧ G.Adj b z.val ∧
        G.Adj (keyVertex G B C q hs L z hk).val b}

end TPerfect
end
