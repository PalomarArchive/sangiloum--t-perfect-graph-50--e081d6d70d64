module
public import Mathlib
public import TPerfect.IsTPerfect
import TPerfect.Internal.TheoremA

public section
namespace TPerfect
variable {V : Type*}

theorem theoremA [Fintype V] (G : SimpleGraph V)
    (ht : IsTPerfect G) :
    G.Colorable 50 :=
by exact TPerfect.Internal.theoremA G ht

end TPerfect
end
