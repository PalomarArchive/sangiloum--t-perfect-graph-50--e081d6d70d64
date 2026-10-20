module
public import TPerfect.Extension
public import TPerfect.Potential
import TPerfect.Internal.OppositeExtension

public section
namespace TPerfect

/-- A potential budget of three gives an opposite-parity extension retaining budget c. -/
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
      (c.toNat : ℕ∞) ≤ potential G C' q' :=
by exact TPerfect.Internal.opposite_extension G c hc B C q hsetting hpotential

end TPerfect
end
