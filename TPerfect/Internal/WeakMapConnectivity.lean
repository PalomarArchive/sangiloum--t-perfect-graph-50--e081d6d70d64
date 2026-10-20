module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Connectivity under quotient maps whose edges may collapse to equal vertices. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- A map carrying each edge to an edge or a single vertex preserves reachability. -/
theorem reachable_of_adj_eq_or_adj {V W : Type*} (G : SimpleGraph V)
    (H : SimpleGraph W) (f : V → W)
    (hf : ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {u v : V} (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy p ih =>
    rcases hf x y hxy with he | ha
    · rw [he]
      exact ih
    · exact ha.reachable.trans ih

/-- A surjective quotient map preserving edges up to collapse preserves connectedness. -/
theorem connected_of_surjective_adj_eq_or_adj {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (hc : G.Connected)
    (f : V → W) (hs : Function.Surjective f)
    (hf : ∀ x y, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y)) : H.Connected := by
  obtain ⟨v⟩ := hc.nonempty
  letI : Nonempty W := ⟨f v⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  exact reachable_of_adj_eq_or_adj G H f hf (hc a b)

end TPerfect.Internal
end
