module
public import TPerfect.MaxInternalDepth

@[expose] public section
namespace TPerfect

/-- The source's B₀ᵗ, on its stated depth interval. -/
def gradingBZero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (t : {t : ℕ // 6 ≤ t ∧ t ≤ maxInternalDepth G C q hs.2.2.2}) : Set V :=
  {b | b ∈ B ∧ ∀ v : ↥(C ∪ {q}),
    internalDepth G C q hs.2.2.2 v ≤ t.val - 3 → ¬ G.Adj b v.val}

end TPerfect
end
