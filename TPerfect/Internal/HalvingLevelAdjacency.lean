module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Dist
import TPerfect.Internal.DistanceBound

/-! Level adjacency and anticompleteness from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Edges join levels at most one apart, so levels separated by two are anticomplete. -/
theorem halving_level_adjacency {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (v : V) :
    let L : ℕ → Set V := fun i => {x | G.dist v x = i}
    (∀ (x y : V), G.Adj x y →
      Nat.dist (G.dist v x) (G.dist v y) ≤ 1) ∧
    (∀ (i j : ℕ), 2 ≤ Nat.dist i j →
      ∀ (x : V), x ∈ L i →
        ∀ (y : V), y ∈ L j → ¬G.Adj x y) := by
  dsimp only
  have hlevel (x y : V) (hxy : G.Adj x y) :
      Nat.dist (G.dist v x) (G.dist v y) ≤ 1 := by
    obtain ⟨hx, hy⟩ := dist_le_add_one_and_dist_le_add_one_of_adj G
      (hconn v x) (hconn v y) hxy
    unfold Nat.dist
    omega
  constructor
  · exact hlevel
  · intro i j hij x hx y hy hxy
    change G.dist v x = i at hx
    change G.dist v y = j at hy
    have hdist := hlevel x y hxy
    rw [hx, hy] at hdist
    omega

end TPerfect.Internal
end
