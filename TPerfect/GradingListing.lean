module
public import TPerfect.MaxInternalDepth

@[expose] public section
namespace TPerfect

structure GradingListing {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected) where
  length : ℕ
  enumeration : Fin length ≃
    {v : ↥(C ∪ {q}) // internalDepth G C q hconn v < maxInternalDepth G C q hconn}
  depth_monotone : Monotone (fun i => internalDepth G C q hconn (enumeration i).val)

end TPerfect
end
