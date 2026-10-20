module
public import TPerfect.InternalDepth

@[expose] public section
namespace TPerfect

noncomputable def maxInternalDepth {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected) : ℕ := by
  classical
  exact Finset.univ.sup'
    ⟨⟨q, Or.inr (Set.mem_singleton q)⟩, Finset.mem_univ _⟩
    (internalDepth G C q hconn)

end TPerfect
end
