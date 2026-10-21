/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.Halving
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

/-! A high chromatic breadth-first level in a connected component, from
the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Halving supplies a level needing at least twenty-three colours; stability
of the first seven levels forces its index to be at least seven. -/
theorem core_high_level {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected)
    (hodd : TPerfect.OddGirthAtLeast G 15)
    (hχ : 45 ≤ G.chromaticNumber.toNat) (v : V) :
    ∃ t : ℕ, 7 ≤ t ∧
      23 ≤ (G.induce {x : V | G.dist v x = t}).chromaticNumber.toNat := by
  classical
  obtain ⟨_, hbound, hstable⟩ := halving G hconn v
  have hex : ∃ t : ℕ,
      23 ≤ (G.induce {x : V | G.dist v x = t}).chromaticNumber.toNat := by
    by_contra! hlow
    have hmax : (Finset.range (Fintype.card V)).sup
        (fun i => (G.induce {x : V | G.dist v x = i}).chromaticNumber) ≤
        (22 : ℕ∞) := by
      apply Finset.sup_le
      intro i _
      have hfin : (G.induce {x : V | G.dist v x = i}).chromaticNumber ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          SimpleGraph.chromaticNumber_le_card
      rw [← ENat.natCast_toNat hfin]
      exact_mod_cast (show
        (G.induce {x : V | G.dist v x = i}).chromaticNumber.toNat ≤ 22 by
        have := hlow i
        omega)
    have hle : G.chromaticNumber ≤ (44 : ℕ∞) := by
      calc
        G.chromaticNumber ≤ 2 * (Finset.range (Fintype.card V)).sup
            (fun i => (G.induce {x : V | G.dist v x = i}).chromaticNumber) := hbound
        _ ≤ 2 * (22 : ℕ∞) := mul_le_mul_right hmax 2
        _ = 44 := by norm_num
    have : G.chromaticNumber.toNat ≤ (44 : ℕ) := ENat.toNat_le_of_le_natCast hle
    omega
  obtain ⟨t, htχ⟩ := hex
  refine ⟨t, ?_, htχ⟩
  by_contra ht
  have htlow : t ≤ 6 := by omega
  have hindep := hstable hodd t htlow
  have hc : (G.induce {x : V | G.dist v x = t}).Colorable 1 := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
    intro x y hxy
    have hxy' : G.Adj x.val y.val := hxy
    exact False.elim
      ((G.isIndepSet_iff.mp hindep) x.property y.property hxy'.ne hxy')
  have : (G.induce {x : V | G.dist v x = t}).chromaticNumber.toNat ≤ (1 : ℕ) :=
    ENat.toNat_le_of_le_natCast hc.chromaticNumber_le
  omega

end TPerfect.Internal
