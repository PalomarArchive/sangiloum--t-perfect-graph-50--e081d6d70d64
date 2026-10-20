module
public import TPerfect.InternalDepth

@[expose] public section
namespace TPerfect

/-- Plainness, with B₀ at the vertex's depth expanded literally. -/
def is_plain {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Prop :=
  ∀ b ∈ B, G.Adj b z.val → ∀ v : ↥(C ∪ {q}),
    internalDepth G C q hs.2.2.2 v ≤
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 3 →
    ¬ G.Adj b v.val

end TPerfect
end
