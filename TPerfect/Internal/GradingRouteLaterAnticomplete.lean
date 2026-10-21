/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRoutes
public import TPerfect.GradingLater
import TPerfect.Internal.GradingRouteKeyed

/-! Later vertices avoid the fixed route except for its endpoint
(the source manuscript). -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal

/-- Clause (b) of Route to a vertex for the actual fixed prefix and witness choices. -/
theorem grading_route_later_anticomplete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    let R := gradingRoute G B C q hs L W P z
    let Z : Set V := {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
      wF.val = w ∧ grading_earlier G B C q hs L z wF}
    ∀ w ∈ Z, ∀ x ∈ ({v : V | v ∈ R.support} \ {z.val}), ¬ G.Adj w x := by
  classical
  dsimp only
  rintro w ⟨wF, rfl, hw⟩ x ⟨hx, hxz⟩ hwx
  have hne : x ≠ z.val := hxz
  by_cases hp : is_plain G B C q hs z
  · obtain ⟨i, hix, hi, _⟩ :=
      ((grading_routes G B C q hs L W P z).2.2.1 hp).1 x hx hne
    exact ((grading_later_vertices G B C q hs L z).1 hp wF hw).2.1 i hi
      (hix.symm ▸ hwx.symm)
  · have hk : is_keyed G B C q hs z := hp
    have hlater := (grading_later_vertices G B C q hs L z).2 hk wF hw
    have hx := (grading_route_keyed_support_iff G B C q hs L W P z hk x).mp hx
    rcases hx with (hx | hxb) | hxz
    · obtain ⟨i, hix, hi, _⟩ :=
        ((grading_routes G B C q hs L W P z).2.2.2 hk).1 x hx
      exact hlater.2.1 i hi (hix.symm ▸ hwx.symm)
    · subst x
      exact hlater.2.2 (W z hk).val (W z hk).property.1 hwx.symm
        (keyIndex G B C q hs L z hk) le_rfl (W z hk).property.2.2.symm
    · exact hne hxz

end TPerfect.Internal
end
