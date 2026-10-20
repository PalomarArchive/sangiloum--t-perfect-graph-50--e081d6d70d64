module
public import TPerfect.OddGirthAtLeast
public import TPerfect.QuasiFiveArithmeticRopeV2
import TPerfect.Internal.RopeV2

public section
namespace TPerfect

/-- Odd girth at least fifteen and twenty-three colours force a cyclic rope in X. -/
theorem exists_quasi_five_arithmetic_rope_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V)
    (ho : OddGirthAtLeast G 15)
    (hχ : 23 ≤ (G.induce X).chromaticNumber.toNat) :
    ∃ (q : Fin 5 → V)
      (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))),
      is_quasi_five_arithmetic_rope_v2 G X q Q :=
by exact TPerfect.Internal.exists_quasi_five_arithmetic_rope_v2 G X ho hχ

end TPerfect
end
