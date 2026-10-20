module

public import TPerfect.Internal.HalvingParityColouring
public import TPerfect.Internal.HalvingLowLevelStability
public import Mathlib.Data.Nat.Dist
import TPerfect.Internal.HalvingLevelAdjacency

/-! The complete halving lemma from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Distance levels are anticomplete two apart and give the factor-two chromatic bound;
under odd girth at least fifteen, levels zero through six are stable. -/
theorem halving {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (v : V) :
    let L : ℕ → Set V := fun i => {x | G.dist v x = i}
    let M : ℕ∞ := (Finset.range (Fintype.card V)).sup
      (fun i => (G.induce (L i)).chromaticNumber)
    (∀ i j : ℕ, 2 ≤ Nat.dist i j →
      ∀ x : V, x ∈ L i → ∀ y : V, y ∈ L j → ¬G.Adj x y) ∧
    G.chromaticNumber ≤ 2 * M ∧
    (OddGirthAtLeast G 15 →
      ∀ i : ℕ, i ≤ 6 → G.IsIndepSet (L i)) := by
  classical
  dsimp only
  refine ⟨(halving_level_adjacency G hconn v).2, ?_, ?_⟩
  · let f : ℕ → ℕ∞ := fun i => (G.induce {x | G.dist v x = i}).chromaticNumber
    let s := Finset.range (Fintype.card V)
    have hE : (s.filter fun i => Even i).sup f ≤ s.sup f :=
      Finset.sup_mono (Finset.filter_subset _ _)
    have hO : (s.filter fun i => Odd i).sup f ≤ s.sup f :=
      Finset.sup_mono (Finset.filter_subset _ _)
    calc
      G.chromaticNumber ≤ (s.filter fun i => Even i).sup f +
          (s.filter fun i => Odd i).sup f := halving_parity_colouring G hconn v
      _ ≤ s.sup f + s.sup f := add_le_add hE hO
      _ = 2 * s.sup f := (two_mul (s.sup f)).symm
  · intro hodd i hi
    exact halving_low_level_stability G hconn v hodd i hi

end TPerfect.Internal
end
