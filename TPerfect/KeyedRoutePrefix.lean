module
public import TPerfect.GradingRoutePrefixes

@[expose] public section
namespace TPerfect

/-- The selected shortest internal prefix of a keyed vertex's route. -/
noncomputable def keyedRoutePrefix {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hk : is_keyed G B C q hs z) :
    (G.induce (C ∪ {q})).Walk
      ⟨q, Or.inr (Set.mem_singleton q)⟩ (keyVertex G B C q hs L z hk) :=
  (P.2 z hk).val

end TPerfect
end
