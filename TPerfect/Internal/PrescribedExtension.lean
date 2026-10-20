module
public import TPerfect.Extension
public import TPerfect.Potential
import TPerfect.Internal.PrescribedParityConstruction

public section
namespace TPerfect.Internal

/-- The complete prescribed-parity proposition assembled from the audited source construction. -/
theorem prescribed_extension {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : ℤ) (hc : 2 ≤ c) (δ : ℕ) (hδ : δ ∈ ({0, 1} : Set ℕ))
    (B C : Set V) (q : V)
    (hsetting : TPerfect.is_extension_setting G B C q)
    (hpotential : ((c + 1).toNat : ℕ∞) ≤ TPerfect.potential G C q) :
    ∃ (B' C' : Set V) (q' : V) (Q : G.Walk q q'),
      TPerfect.is_extension G B C q B' C' q' {Q} ∧
      Q.length % 2 = δ ∧ (c.toNat : ℕ∞) ≤ TPerfect.potential G C' q' := by
  exact prescribed_parity_construction G c hc δ hδ B C q hsetting hpotential

end TPerfect.Internal
end
