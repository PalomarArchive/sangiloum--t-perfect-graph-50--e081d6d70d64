module
public import TPerfect.GradingRoute

@[expose] public section
namespace TPerfect

/-- Route parity, represented by its residue in `Fin 2`. -/
noncomputable def gradingRouteParity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Fin 2 :=
  ⟨(gradingRoute G B C q hs L W P z).length % 2, Nat.mod_lt _ (by decide)⟩

end TPerfect
end
