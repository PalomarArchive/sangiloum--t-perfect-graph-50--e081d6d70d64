module
public import TPerfect.KeyVertex

@[expose] public section
namespace TPerfect

noncomputable def keyDepth {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hk : is_keyed G B C q hs z) : ℕ :=
  internalDepth G C q hs.2.2.2 (keyVertex G B C q hs L z hk)

end TPerfect
end
