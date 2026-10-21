/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRouteParity
public import TPerfect.GradingEarlier
public import TPerfect.Potential
import TPerfect.Internal.GradingEarlierOfAdj
import TPerfect.Internal.StableDeletionTraceColouring
import Lean.Elab.Tactic.Omega

/-! The literal active vertices and colour budget in the opposite-parity
construction, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

variable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)

/-- The actual fixed route parity colours the complement of the literal active set. -/
theorem opposite_active_complement_coloring :
    let F := C \ closedBall G q 5
    let A : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
      zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
        G.Adj u.val zF.val ∧ grading_earlier G B C q hs L u zF ∧
        gradingRouteParity G B C q hs L W P u = gradingRouteParity G B C q hs L W P zF}
    ∃ p : (G.induce (F \ A)).Coloring (Fin 2),
      ∀ z : ↥(F \ A), p z = gradingRouteParity G B C q hs L W P
        ⟨z.val, z.property.1.1, lt_of_not_ge z.property.1.2⟩ := by
  classical
  dsimp only
  let F := C \ closedBall G q 5
  let A : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
    zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
      G.Adj u.val zF.val ∧ grading_earlier G B C q hs L u zF ∧
      gradingRouteParity G B C q hs L W P u = gradingRouteParity G B C q hs L W P zF}
  let far (z : ↥(F \ A)) : {z : V // z ∈ C ∧ 5 < G.edist q z} :=
    ⟨z.val, z.property.1.1, lt_of_not_ge z.property.1.2⟩
  let color (z : ↥(F \ A)) := gradingRouteParity G B C q hs L W P (far z)
  have hvalid : ∀ {x y : ↥(F \ A)}, (G.induce (F \ A)).Adj x y → color x ≠ color y := by
    intro x y hxy hsame
    obtain hEarlier | hEarlier := grading_earlier_or_earlier_of_adj
      G B C q hs L W (far x) (far y) hxy
    · exact y.property.2 ⟨far y, rfl, far x, hxy, hEarlier, hsame⟩
    · exact x.property.2 ⟨far x, rfl, far y, hxy.symm, hEarlier, hsame.symm⟩
  exact ⟨Coloring.mk color hvalid, fun _ => rfl⟩

/-- Removing the two parity classes outside the active set costs at most two
colours, leaving the budget required by Joint. -/
theorem opposite_active_budget (c : ℤ) (hc : 2 ≤ c)
    (hpotential : ((c + 3).toNat : ℕ∞) ≤ potential G C q) :
    let A : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
      zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
        G.Adj u.val zF.val ∧ grading_earlier G B C q hs L u zF ∧
        gradingRouteParity G B C q hs L W P u = gradingRouteParity G B C q hs L W P zF}
    ((c + 1).toNat : ℕ∞) ≤ (G.induce A).chromaticNumber := by
  classical
  dsimp only
  let F := C \ closedBall G q 5
  let A : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
    zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
      G.Adj u.val zF.val ∧ grading_earlier G B C q hs L u zF ∧
      gradingRouteParity G B C q hs L W P u = gradingRouteParity G B C q hs L W P zF}
  change ((c + 1).toNat : ℕ∞) ≤ (G.induce A).chromaticNumber
  obtain ⟨p, _⟩ := opposite_active_complement_coloring G B C q hs L W P
  change (G.induce (F \ A)).Coloring (Fin 2) at p
  have hAF : A ⊆ F := by
    rintro x ⟨z, rfl, _⟩
    exact ⟨z.property.1, not_le.mpr z.property.2⟩
  let M : Set V := A ∪ {x | ∃ hx : x ∈ F \ A, p ⟨x, hx⟩ = 1}
  have hMF : M ⊆ F := by
    rintro x (hx | ⟨hx, _⟩)
    · exact hAF hx
    · exact hx.1
  have hAM : A ⊆ M := Set.subset_union_left
  have hzero : G.IsIndepSet (F \ M) := by
    apply G.isIndepSet_iff.mpr
    intro x hx y hy _ hxy
    have hxA : x ∉ A := fun h => hx.2 (Or.inl h)
    have hyA : y ∉ A := fun h => hy.2 (Or.inl h)
    let xf : ↥(F \ A) := ⟨x, hx.1, hxA⟩
    let yf : ↥(F \ A) := ⟨y, hy.1, hyA⟩
    have hx1 : p xf ≠ 1 := fun h => hx.2 (Or.inr ⟨xf.property, h⟩)
    have hy1 : p yf ≠ 1 := fun h => hy.2 (Or.inr ⟨yf.property, h⟩)
    have hxe : (p xf).val ≠ 1 := fun h => hx1 (Fin.ext h)
    have hye : (p yf).val ≠ 1 := fun h => hy1 (Fin.ext h)
    have hval : (p xf).val = (p yf).val := by
      have hxl := (p xf).isLt
      have hyl := (p yf).isLt
      omega
    exact p.valid (v := xf) (w := yf) hxy (Fin.ext hval)
  have hone : G.IsIndepSet (M \ A) := by
    apply G.isIndepSet_iff.mpr
    intro x hx y hy _ hxy
    obtain ⟨hxF, hpx⟩ := hx.1.resolve_left hx.2
    obtain ⟨hyF, hpy⟩ := hy.1.resolve_left hy.2
    exact p.valid (v := ⟨x, hxF⟩) (w := ⟨y, hyF⟩) hxy (hpx.trans hpy.symm)
  have hchi0 := chromaticNumber_toNat_induce_le_add_one_of_diff_indep G F M hMF hzero
  have hchi1 := chromaticNumber_toNat_induce_le_add_one_of_diff_indep G M A hAM hone
  have hfin : (G.induce F).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.induce F).chromaticNumber_le_card
  change ((c + 3).toNat : ℕ∞) ≤ (G.induce F).chromaticNumber at hpotential
  have hpotnat : (c + 3).toNat ≤ (G.induce F).chromaticNumber.toNat := by
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hpotential hfin
  have hbudget : (c + 1).toNat ≤ (G.induce A).chromaticNumber.toNat := by omega
  exact (ENat.natCast_le_natCast.mpr hbudget).trans (ENat.natCast_toNat_le_self _)

end TPerfect.Internal
