module
public import TPerfect.OddGirthAtLeast

@[expose] public section
namespace TPerfect

/-- Disjoint sets B and C, with every vertex of C adjacent to some vertex of B. -/
def covers {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B C : Set V) : Prop :=
  Disjoint B C ∧ ∀ c ∈ C, ∃ b ∈ B, G.Adj b c

end TPerfect
end
