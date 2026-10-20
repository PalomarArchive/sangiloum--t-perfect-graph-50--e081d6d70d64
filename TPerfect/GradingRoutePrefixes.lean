module
public import TPerfect.ParentVertexCharacterization
public import TPerfect.KeyVertexCharacterization
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section
namespace TPerfect

/-- A fixed choice of one shortest internal prefix for each plain or keyed vertex. -/
def GradingRoutePrefixes {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2) : Type _ :=
  ((z : {z : V // z ∈ C ∧ 5 < G.edist q z}) →
    (hp : is_plain G B C q hs z) →
      {p : (G.induce (C ∪ {q})).Walk
        ⟨q, Or.inr (Set.mem_singleton q)⟩ (parentVertex G B C q hs L z hp) //
          p.IsPath ∧ p.length =
            internalDepth G C q hs.2.2.2 (parentVertex G B C q hs L z hp)}) ×
  ((z : {z : V // z ∈ C ∧ 5 < G.edist q z}) →
    (hk : is_keyed G B C q hs z) →
      {p : (G.induce (C ∪ {q})).Walk
        ⟨q, Or.inr (Set.mem_singleton q)⟩ (keyVertex G B C q hs L z hk) //
          p.IsPath ∧ p.length =
            internalDepth G C q hs.2.2.2 (keyVertex G B C q hs L z hk)})

end TPerfect
end
