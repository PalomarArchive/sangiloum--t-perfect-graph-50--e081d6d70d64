module
public import TPerfect.OddGirthAtLeast
public import TPerfect.IsTPerfect
public import TPerfect.OddWheel
public import TPerfect.TMinor
import TPerfect.RopeV2
import TPerfect.SphereRopeV2
import TPerfect.Internal.CoreAmbientHighLevel
import TPerfect.Internal.Reduce
import TPerfect.TMinorClosure

/-! The core odd-wheel proposition and the approved fifty-color conclusion. -/
public section
namespace TPerfect.Internal

/-- Odd girth at least fifteen and chromatic number at least forty-five force an odd-wheel minor. -/
theorem core_odd_wheel_minor_v2 {V : Type u} [Fintype V]
    (G : SimpleGraph V) (ho : OddGirthAtLeast G 15)
    (hchi : 45 ≤ G.chromaticNumber.toNat) :
    ∃ (W : Type u) (instW : Fintype W), letI := instW
      ∃ H : SimpleGraph W, is_t_minor G H ∧ is_odd_wheel H := by
  classical
  obtain ⟨v,t,ht,hlevel⟩ := core_ambient_high_level G ho hchi
  obtain ⟨q,Q,hr⟩ := TPerfect.exists_quasi_five_arithmetic_rope_v2 G
    {x : V | G.edist v x = (t : ℕ∞)} ho hlevel
  have ho7 : OddGirthAtLeast G 7 := by
    intro x C hC hodd
    exact (show 7 ≤ 15 by decide).trans (ho x C hC hodd)
  exact TPerfect.sphere_rope_v2 G ho7 v t (by omega) ⟨q,Q,hr⟩

/-- The full approved fifty-color conclusion, from actual stable deletions and the core proposition. -/
theorem fifty_colourable_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ht : IsTPerfect G) : G.Colorable 50 := by
  classical
  have hchi : G.chromaticNumber.toNat ≤ 50 := by
    by_contra hn
    obtain ⟨W,ho,hretain⟩ := (reduce G ht).1
    have h45 : 45 ≤ (G.induce W).chromaticNumber.toNat := by omega
    have hw := core_odd_wheel_minor_v2 (G.induce W) ho h45
    exact TPerfect.t_minor_and_odd_wheel.2.2 (G.induce W) (isTPerfect_induce G W ht) hw
  exact SimpleGraph.Colorable.mono hchi (SimpleGraph.colorable_chromaticNumber_of_fintype G)

end TPerfect.Internal
end
