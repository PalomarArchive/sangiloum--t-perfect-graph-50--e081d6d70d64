/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Potential
public import TPerfect.GradingEarlier
import TPerfect.Internal.GeneralComponentChoice
import TPerfect.GradingBlocks
import TPerfect.Internal.GradingKeyWitnessFamilyExistence

public section
namespace TPerfect.Internal

/-- A highly chromatic component has an earliest occupied grading block. -/
theorem prescribed_earliest_block {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℤ) (hc : 2 ≤ c)
    (B C : Set V) (q : V)
    (hs : TPerfect.is_extension_setting G B C q)
    (hpotential : ((c + 1).toNat : ℕ∞) ≤ TPerfect.potential G C q)
    (L : TPerfect.GradingListing G C q hs.2.2.2) :
    let F := C \ TPerfect.closedBall G q 5
    let toFar : F → {z : V // z ∈ C ∧ 5 < G.edist q z} :=
      fun z => ⟨z.val, z.property.1, lt_of_not_ge z.property.2⟩
    ∃ H : (G.induce F).ConnectedComponent, ∃ z₀ : H.supp,
      let β : Set F :=
        {z | TPerfect.same_grading_block G B C q hs L (toFar z) (toFar z₀.val)}
      let W : Set H.supp := {z | z.val ∈ β}
      H.toSimpleGraph.Connected ∧
      ((c + 1).toNat : ℕ∞) ≤ H.toSimpleGraph.chromaticNumber ∧
      (∀ z : H.supp,
        TPerfect.same_grading_block G B C q hs L (toFar z₀.val) (toFar z.val) ∨
        TPerfect.grading_earlier G B C q hs L (toFar z₀.val) (toFar z.val)) ∧
      W.Nonempty ∧ H.toSimpleGraph.IsIndepSet W ∧
      (∀ a b : W, ∃ p : G.Walk a.val.val.val b.val.val.val,
        Even p.length ∧ p.length ≤ 4) ∧
      (∀ a : W, ∀ z : H.supp, z ∉ W →
        TPerfect.grading_earlier G B C q hs L (toFar a.val.val) (toFar z.val)) := by
  classical
  let F := C \ TPerfect.closedBall G q 5
  have hfin : (G.induce F).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.induce F).chromaticNumber_le_card
  have hnat : (c + 1).toNat ≤ (G.induce F).chromaticNumber.toNat := by
    change ((c + 1).toNat : ℕ∞) ≤ (G.induce F).chromaticNumber at hpotential
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hpotential hfin
  have hpos : 0 < (G.induce F).chromaticNumber.toNat := by
    have hcpos : 0 < (c + 1).toNat := by omega
    omega
  obtain ⟨H, hH⟩ := exists_component_chromaticNumber_eq (G.induce F) hpos
  let far := fun z : H.supp =>
    (⟨z.val.val, z.val.property.1,
      lt_of_not_ge z.val.property.2⟩ : {z : V // z ∈ C ∧ 5 < G.edist q z})
  let code := fun z : H.supp => TPerfect.gradingBlockCode G B C q hs L (far z)
  let lexCode := fun z : H.supp =>
    (toLex ((code z).1, toLex (code z).2) : ℕ ×ₗ (ℕ ×ₗ Fin L.length))
  let : Nonempty H.supp := H.connected_toSimpleGraph.nonempty
  obtain ⟨z₀, _, hmin⟩ := Finset.exists_min_image Finset.univ lexCode Finset.univ_nonempty
  have code_eq_of_lex_eq {a b : H.supp} (heq : lexCode a = lexCode b) :
      code a = code b := by
    have heq' := congrArg ofLex heq
    have hfirst : (code a).1 = (code b).1 := congrArg Prod.fst heq'
    have hsecond : (code a).2 = (code b).2 :=
      congrArg ofLex (congrArg Prod.snd heq')
    exact Prod.ext hfirst hsecond
  have earlier_of_lex_lt {a b : H.supp} (hlt : lexCode a < lexCode b) :
      TPerfect.grading_earlier G B C q hs L (far a) (far b) := by
    change Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (code a) (code b)
    simpa only [lexCode, Prod.Lex.toLex_lt_toLex, Prod.lex_def] using hlt
  obtain ⟨K⟩ := TPerfect.nonempty_grading_key_witnesses G B C q hs L
  refine ⟨H, z₀, H.connected_toSimpleGraph, hH ▸ hpotential, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases eq_or_lt_of_le (hmin z (Finset.mem_univ z)) with heq | hlt
    · exact Or.inl (code_eq_of_lex_eq heq)
    · exact Or.inr (earlier_of_lex_lt hlt)
  · exact ⟨z₀, rfl⟩
  · apply H.toSimpleGraph.isIndepSet_iff.mpr
    intro a ha b hb _
    have hsame : TPerfect.same_grading_block G B C q hs L (far a) (far b) :=
      ha.trans hb.symm
    exact (TPerfect.grading_blocks G B C q hs L K (far a) (far b) hsame).1
  · intro a b
    exact (TPerfect.grading_blocks G B C q hs L K (far a.val) (far b.val)
      (a.property.trans b.property.symm)).2
  · intro a z hz
    have hle : lexCode a.val ≤ lexCode z := by
      have heq : lexCode a.val = lexCode z₀ := by
        unfold lexCode code
        rw [a.property]
      rw [heq]
      exact hmin z (Finset.mem_univ z)
    have hne : lexCode a.val ≠ lexCode z := by
      intro heq
      apply hz
      exact (code_eq_of_lex_eq heq).symm.trans a.property
    exact earlier_of_lex_lt (lt_of_le_of_ne hle hne)

end TPerfect.Internal
end
