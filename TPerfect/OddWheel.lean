module
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Algebra.Ring.Parity

/-! Whole odd wheels, the source manuscript. -/

@[expose] public section
namespace TPerfect

/-- The whole graph consists of an odd cycle and one additional universal hub. -/
def is_odd_wheel {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ), 3 ≤ n ∧ Odd n ∧
    ∃ (u : V) (f : Fin n → V),
      Function.Injective f ∧
      (∀ i, u ≠ f i) ∧
      (∀ x : V, x = u ∨ ∃ i, x = f i) ∧
      (∀ x y : V, G.Adj x y ↔
        (x = u ∧ ∃ j, y = f j) ∨
        (y = u ∧ ∃ i, x = f i) ∨
        ∃ i j, x = f i ∧ y = f j ∧ (SimpleGraph.cycleGraph n).Adj i j)

end TPerfect
end
