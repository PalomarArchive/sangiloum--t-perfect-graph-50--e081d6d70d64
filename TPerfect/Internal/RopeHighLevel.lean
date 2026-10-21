/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.Halving
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

/-! The second halving's high-level numerical consequence, from
the source manuscript. -/

public section

namespace TPerfect.Internal

/-- In a connected graph needing twenty-three colours, halving supplies a level
needing twelve colours. Odd girth fifteen puts that level above the first seven. -/
theorem rope_high_level {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hc : H.Connected)
    (ho : TPerfect.OddGirthAtLeast H 15)
    (hχ : 23 ≤ H.chromaticNumber.toNat) (o : V) :
    ∃ s : ℕ, 6 ≤ s ∧
      12 ≤ (H.induce {x : V | H.dist o x = s + 1}).chromaticNumber.toNat := by
  classical
  obtain ⟨_, hbound, hstable⟩ := halving H hc o
  have hex : ∃ j : ℕ,
      12 ≤ (H.induce {x : V | H.dist o x = j}).chromaticNumber.toNat := by
    by_contra! hlow
    have hmax : (Finset.range (Fintype.card V)).sup
        (fun i => (H.induce {x : V | H.dist o x = i}).chromaticNumber) ≤
        (11 : ℕ∞) := by
      apply Finset.sup_le
      intro i _
      have hfin : (H.induce {x : V | H.dist o x = i}).chromaticNumber ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          SimpleGraph.chromaticNumber_le_card
      rw [← ENat.natCast_toNat hfin]
      exact_mod_cast (show
        (H.induce {x : V | H.dist o x = i}).chromaticNumber.toNat ≤ 11 by
        have := hlow i
        omega)
    have hle : H.chromaticNumber ≤ (22 : ℕ∞) := by
      calc
        H.chromaticNumber ≤ 2 * (Finset.range (Fintype.card V)).sup
            (fun i => (H.induce {x : V | H.dist o x = i}).chromaticNumber) := hbound
        _ ≤ 2 * (11 : ℕ∞) := mul_le_mul_right hmax 2
        _ = 22 := by norm_num
    have : H.chromaticNumber.toNat ≤ (22 : ℕ) := ENat.toNat_le_of_le_natCast hle
    omega
  obtain ⟨j, hjχ⟩ := hex
  have hj : 7 ≤ j := by
    by_contra hj
    have hjlow : j ≤ 6 := by omega
    have hindep := hstable ho j hjlow
    have hcolour : (H.induce {x : V | H.dist o x = j}).Colorable 1 := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
      intro x y hxy
      have hxy' : H.Adj x.val y.val := hxy
      exact False.elim
        ((H.isIndepSet_iff.mp hindep) x.property y.property hxy'.ne hxy')
    have : (H.induce {x : V | H.dist o x = j}).chromaticNumber.toNat ≤ (1 : ℕ) :=
      ENat.toNat_le_of_le_natCast hcolour.chromaticNumber_le
    omega
  refine ⟨j - 1, by omega, ?_⟩
  have hj_eq : j - 1 + 1 = j := by omega
  rw [hj_eq]
  exact hjχ

end TPerfect.Internal
