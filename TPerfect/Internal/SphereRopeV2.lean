module
public import TPerfect.OddGirthAtLeast
public import TPerfect.QuasiFiveArithmeticRopeV2
public import TPerfect.OddWheel
public import TPerfect.TMinor
import TPerfect.Internal.SphereRopeConstructionV2

public section
namespace TPerfect.Internal

theorem sphere_rope_v2 {V : Type u} [Fintype V]
    (G : SimpleGraph V) (ho : OddGirthAtLeast G 7) (u : V) (t : ℕ) (ht : 4 ≤ t)
    (hrope : ∃ (q : Fin 5 → V)
      (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))),
      is_quasi_five_arithmetic_rope_v2 G {x : V | G.edist u x = (t : ℕ∞)} q Q) :
    ∃ (W : Type u) (instW : Fintype W), letI := instW
      ∃ H : SimpleGraph W, is_t_minor G H ∧ is_odd_wheel H := by
  exact sphere_rope_construction_v2 G ho u t ht hrope

end TPerfect.Internal
end
