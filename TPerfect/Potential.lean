module
public import TPerfect.ClosedBall

@[expose] public section
namespace TPerfect

/-- The chromatic number of C outside the ambient closed radius-five ball at q. -/
noncomputable def potential {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V) : ℕ∞ :=
  (G.induce (C \ closedBall G q 5)).chromaticNumber

end TPerfect
end
