module

public import TPerfect.RopeSetting
public import TPerfect.Internal.HalvingLevelAdjacency

/-! Anticompleteness of rope levels from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Any two rope levels whose indices differ by at least two are anticomplete. -/
theorem rope_level_separation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (hrope : TPerfect.is_rope_setting G X o s Cstar Bstar q1) :
    let L : ℕ → Set V := fun i =>
      Subtype.val '' {v : X | (G.induce X).dist o v = i}
    ∀ i j : ℕ, 2 ≤ Nat.dist i j →
      ∀ u : V, u ∈ L i → ∀ v : V, v ∈ L j → ¬ G.Adj u v := by
  classical
  have hconn : (G.induce X).Connected := hrope.2.1
  have hsep := (halving_level_adjacency (G.induce X) hconn o).2
  dsimp only
  intro i j hij u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  exact hsep i j hij x hx y hy huv

end TPerfect.Internal
end
