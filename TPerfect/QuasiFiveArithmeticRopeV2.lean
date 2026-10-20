module
public import Mathlib

@[expose] public section
namespace TPerfect

/-- The five cyclic anchors and two path alternatives form a quasi-5-arithmetic rope in `X`. -/
def is_quasi_five_arithmetic_rope_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V)
    (q : Fin 5 → V)
    (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))) : Prop :=
  (∀ (i : Fin 5) (h : Fin 2), (Q i h).IsPath) ∧
  (∀ (i : Fin 5) (h : Fin 2), ∀ v ∈ (Q i h).support, v ∈ X) ∧
  (∀ i : Fin 5, Odd (Q i 0).length) ∧
  (∀ i : Fin 5, Even (Q i 1).length ∨ Even (Q (i + 1) 1).length) ∧
  (∀ choice : Fin 5 → Fin 2,
    let C : G.Walk (q 0) (q 0) :=
      (Q 0 (choice 0)).append
        ((Q 1 (choice 1)).append
          ((Q 2 (choice 2)).append
            ((Q 3 (choice 3)).append (Q 4 (choice 4)))))
    C.IsCycle ∧ C.toSubgraph.IsInduced) ∧
  (∀ i j : Fin 5, i ≠ j → (6 : ℕ∞) ≤ G.edist (q i) (q j))

end TPerfect
end
