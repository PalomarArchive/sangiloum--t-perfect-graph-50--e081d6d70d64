module
public import TPerfect.OddGirthAtLeast
public import TPerfect.QuasiFiveArithmeticRopeV2
public import TPerfect.OddWheel
public import TPerfect.TMinor
import TPerfect.Internal.SphereRopeSingleHubV2
import TPerfect.Internal.OddCycleSingleHubMinor
import TPerfect.Internal.TMinorTransitivity

public section
namespace TPerfect.Internal

theorem sphere_rope_construction_v2 {V : Type u} [Fintype V]
    (G : SimpleGraph V) (ho : OddGirthAtLeast G 7) (u : V) (t : ℕ) (ht : 4 ≤ t)
    (hrope : ∃ (q : Fin 5 → V)
      (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))),
      is_quasi_five_arithmetic_rope_v2 G {x : V | G.edist u x = (t : ℕ∞)} q Q) :
    ∃ (W : Type u) (instW : Fintype W), letI := instW
      ∃ H : SimpleGraph W, is_t_minor G H ∧ is_odd_wheel H := by
  obtain ⟨U,instU,H,hm,a,b,c,hub,A,B,D,ha,hb,hd,hcy,hind,hout,hwhole,
    hsa,hsb,hsc⟩ := sphere_rope_single_hub_v2 G ho u t ht hrope
  letI : Fintype U := instU
  obtain ⟨W,instW,K,hmK,hw⟩ := odd_cycle_single_hub_minor H a b c hub A B D
    hcy hind ha hb hd hout hwhole hsa hsb hsc
  letI : Fintype W := instW
  exact ⟨W,instW,K,t_minor_trans hm hmK,hw⟩

end TPerfect.Internal
end
