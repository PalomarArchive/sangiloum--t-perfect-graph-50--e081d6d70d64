module
public import TPerfect.OddGirthAtLeast

@[expose] public section
namespace TPerfect

/-- The source's rope setting, with all levels computed in G[X]. -/
def is_rope_setting {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V) : Prop :=
  let L : ℕ → Set V := fun i =>
    Subtype.val '' {v : X | (G.induce X).dist o v = i}
  OddGirthAtLeast G 15 ∧ (G.induce X).Connected ∧ 6 ≤ s ∧
    (∃ D : (G.induce (L (s + 1))).ConnectedComponent,
      Subtype.val '' D.supp = Cstar) ∧
    Bstar = L s ∧ q1 ∈ Bstar ∧
    ∃ c ∈ Cstar, G.Adj q1 c

end TPerfect
end
