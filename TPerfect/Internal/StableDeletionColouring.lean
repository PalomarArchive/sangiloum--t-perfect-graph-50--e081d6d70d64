/- Copyright (c) 2026. All rights reserved. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Deleting a stable set costs at most one colour, from
the source manuscript. -/

public section
namespace TPerfect.Internal

/-- An optimal colouring of the induced complement extends by one fresh colour
on a stable set. -/
theorem chromaticNumber_toNat_le_induce_compl_add_one
    {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hS : G.IsIndepSet S) :
    G.chromaticNumber.toNat ≤ (G.induce Sᶜ).chromaticNumber.toNat + 1 := by
  classical
  let n := (G.induce Sᶜ).chromaticNumber.toNat
  obtain ⟨c⟩ := SimpleGraph.colorable_chromaticNumber_of_fintype (G.induce Sᶜ)
  let colour : V → Option (Fin n) := fun x =>
    if hx : x ∈ S then none else some (c ⟨x, hx⟩)
  have valid {x y : V} (hxy : G.Adj x y) : colour x ≠ colour y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact False.elim ((G.isIndepSet_iff.mp hS) hx hy hxy.ne hxy)
    · simp only [colour, dite_eq_left hx, dite_eq_right hy]
      exact fun heq => (Option.some_ne_none _) heq.symm
    · simp only [colour, dite_eq_right hx, dite_eq_left hy, ne_eq, Option.some_ne_none,
        not_false_eq_true]
    · simp only [colour, dite_eq_right hx, dite_eq_right hy]
      intro heq
      exact c.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy (Option.some.inj heq)
  have hc : G.Colorable (n + 1) := by
    simpa only [Fintype.card_option, Fintype.card_fin] using
      (SimpleGraph.Coloring.mk colour valid).colorable
  exact ENat.toNat_le_of_le_natCast hc.chromaticNumber_le

/-- Deleting a stable set lowers the finite chromatic number by at most one,
including when either vertex set is empty. -/
theorem chromaticNumber_toNat_sub_one_le_induce_compl
    {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hS : G.IsIndepSet S) :
    G.chromaticNumber.toNat - 1 ≤ (G.induce Sᶜ).chromaticNumber.toNat := by
  exact Nat.sub_le_iff_le_add.mpr
    (chromaticNumber_toNat_le_induce_compl_add_one G S hS)

end TPerfect.Internal
