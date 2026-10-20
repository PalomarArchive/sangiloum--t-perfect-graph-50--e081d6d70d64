module
public import Mathlib
public import TPerfect.StableSetPolytope
public import TPerfect.TStableSetPolytope

@[expose] public section
namespace TPerfect
variable {V : Type*}

def IsTPerfect [Fintype V] (G : SimpleGraph V) : Prop :=
  stableSetPolytope G = tStableSetPolytope G

end TPerfect
end
