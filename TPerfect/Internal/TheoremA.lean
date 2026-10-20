module
public import TPerfect.IsTPerfect
import TPerfect.Internal.CoreAndFiftyV2

/-! Exact provider for the approved fifty-color theorem. -/
public section
namespace TPerfect.Internal

theorem theoremA {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : IsTPerfect G) : G.Colorable 50 := by
  exact fifty_colourable_v2 G ht

end TPerfect.Internal
end
