module
public import TPerfect.Internal.OppositeExtensionConstruction

/-! Exact provider for the source's opposite-parity extension proposition. -/

public section
namespace TPerfect.Internal

/-- The complete opposite-parity proposition from the audited ordinary construction. -/
theorem opposite_extension {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : ℤ) (hc : 2 ≤ c)
    (B C : Set V) (q : V)
    (hsetting : is_extension_setting G B C q)
    (hpotential : ((c + 3).toNat : ℕ∞) ≤ potential G C q) :
    ∃ (B' C' : Set V) (q' : V) (paths : Finset (G.Walk q q')),
      is_extension G B C q B' C' q' paths ∧
      paths.card = 2 ∧
      (∃ Q₁ ∈ paths, Odd Q₁.length) ∧
      (∃ Q₂ ∈ paths, Even Q₂.length) ∧
      (c.toNat : ℕ∞) ≤ potential G C' q' := by
  exact opposite_extension_construction G c hc B C q hsetting hpotential

end TPerfect.Internal
end
