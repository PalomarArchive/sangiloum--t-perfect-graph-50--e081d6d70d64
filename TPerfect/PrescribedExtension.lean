module
public import TPerfect.Extension
public import TPerfect.Potential
import TPerfect.Internal.PrescribedExtension

public section
namespace TPerfect

theorem prescribed_extension {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : ℤ) (hc : 2 ≤ c) (δ : ℕ) (hδ : δ ∈ ({0, 1} : Set ℕ))
    (B C : Set V) (q : V)
    (hsetting : is_extension_setting G B C q)
    (hpotential : ((c + 1).toNat : ℕ∞) ≤ potential G C q) :
    ∃ (B' C' : Set V) (q' : V) (Q : G.Walk q q'),
      is_extension G B C q B' C' q' {Q} ∧
      Q.length % 2 = δ ∧ (c.toNat : ℕ∞) ≤ potential G C' q' :=
by exact TPerfect.Internal.prescribed_extension G c hc δ hδ B C q hsetting hpotential

end TPerfect
end
