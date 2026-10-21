module

public import TPerfect.TContraction
public import TPerfect.TStableSetPolytope

/-! The literal t-contraction lift and its coordinate/edge bounds. -/

public section
namespace TPerfect.Internal

/-- Complement the contracted vertex coordinate and pull back all others. -/
@[expose] noncomputable def tContractionLift {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (_hs : G.IsIndepSet (G.neighborSet v))
    (x : Quotient (closedStarSetoid G v) → ℝ) : V → ℝ := by
  classical
  exact fun w => if w = v then 1 - x (Quotient.mk (closedStarSetoid G v) v)
    else x (Quotient.mk (closedStarSetoid G v) w)

/-- Every original spoke is tight under the literal lift. -/
theorem tContractionLift_spoke {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (x : Quotient (closedStarSetoid G v) → ℝ) {z : V} (hz : G.Adj v z) :
    tContractionLift G v hs x v + tContractionLift G v hs x z = 1 := by
  classical
  have he : Quotient.mk (closedStarSetoid G v) z =
      Quotient.mk (closedStarSetoid G v) v :=
    Quotient.sound (Or.inr ⟨Or.inr hz, Or.inl rfl⟩)
  simp only [tContractionLift, ite_eq_right hz.ne.symm, he, ite_true]
  ring

/-- Feasibility in the quotient implies every coordinate and edge bound for the lift. -/
theorem tContractionLift_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (x : Quotient (closedStarSetoid G v) → ℝ)
    (hx : letI := Fintype.ofFinite (Quotient (closedStarSetoid G v))
      x ∈ tStableSetPolytope (tContraction G v hs)) :
    (∀ w, 0 ≤ tContractionLift G v hs x w ∧ tContractionLift G v hs x w ≤ 1) ∧
    (∀ a b, G.Adj a b →
      tContractionLift G v hs x a + tContractionLift G v hs x b ≤ 1) := by
  classical
  obtain ⟨hcoord, hedge, _⟩ := hx
  constructor
  · intro w
    by_cases hw : w = v
    · subst w
      have hc := hcoord (Quotient.mk (closedStarSetoid G v) v)
      simp only [tContractionLift, ite_true]
      constructor <;> linarith only [hc.1, hc.2]
    · simpa only [tContractionLift, ite_eq_right hw] using
        hcoord (Quotient.mk (closedStarSetoid G v) w)
  · intro a b hab
    by_cases ha : a = v
    · subst a
      exact (tContractionLift_spoke G v hs x hab).le
    by_cases hb : b = v
    · subst b
      rw [add_comm]
      exact (tContractionLift_spoke G v hs x hab.symm).le
    have hne : Quotient.mk (closedStarSetoid G v) a ≠
        Quotient.mk (closedStarSetoid G v) b := by
      intro he
      have hr := Quotient.exact he
      rcases hr with heq | ⟨haN, hbN⟩
      · exact hab.ne heq
      · have haN' : G.Adj v a := haN.resolve_left ha
        have hbN' : G.Adj v b := hbN.resolve_left hb
        exact hs haN' hbN' hab.ne hab
    have hquot : (tContraction G v hs).Adj
        (Quotient.mk (closedStarSetoid G v) a)
        (Quotient.mk (closedStarSetoid G v) b) :=
      ⟨hne, a, b, rfl, rfl, hab⟩
    simpa only [tContractionLift, ite_eq_right ha, ite_eq_right hb] using hedge _ _ hquot

end TPerfect.Internal
end
