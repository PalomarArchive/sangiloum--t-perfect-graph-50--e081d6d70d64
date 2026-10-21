/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.GradingRouteParity
public import TPerfect.Potential
public import TPerfect.GradingEarlier
import TPerfect.Internal.GeneralComponentChoice
import TPerfect.Internal.OppositeActiveBudget
import TPerfect.Internal.PrescribedJointFarComponent
import TPerfect.GradingBlocks
import Lean.Elab.Tactic.Omega

public section
namespace TPerfect.Internal

/-! Earliest occupied block in an actual active component for opposite parity,
the source manuscript. The active budget is a produced predecessor. -/

/-- The literal active set has a highly chromatic component and an earliest
block fibre with the actual fixed grading's stable and even-walk properties. -/
theorem opposite_earliest_active {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℤ) (hc : 2 ≤ c)
    (B C : Set V) (q : V)
    (hs : TPerfect.is_extension_setting G B C q)
    (L : TPerfect.GradingListing G C q hs.2.2.2)
    (W : TPerfect.GradingKeyWitnesses G B C q hs L)
    (P : TPerfect.GradingRoutePrefixes G B C q hs L)
    (hpotential : ((c + 3).toNat : ℕ∞) ≤ TPerfect.potential G C q) :
    let F : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
      zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
        G.Adj u.val zF.val ∧ TPerfect.grading_earlier G B C q hs L u zF ∧
        TPerfect.gradingRouteParity G B C q hs L W P u =
          TPerfect.gradingRouteParity G B C q hs L W P zF}
    let toFar : F → {z : V // z ∈ C ∧ 5 < G.edist q z} :=
      fun z => ⟨z.val, by
        obtain ⟨a, ha, _⟩ := z.property
        exact ha ▸ a.property⟩
    ∃ H : (G.induce F).ConnectedComponent, ∃ z₀ : H.supp,
      let β : Set F :=
        {z | TPerfect.same_grading_block G B C q hs L (toFar z) (toFar z₀.val)}
      let T : Set H.supp := {z | z.val ∈ β}
      H.toSimpleGraph.Connected ∧
      ((c + 1).toNat : ℕ∞) ≤ H.toSimpleGraph.chromaticNumber ∧
      (∀ z : H.supp,
        TPerfect.same_grading_block G B C q hs L (toFar z₀.val) (toFar z.val) ∨
        TPerfect.grading_earlier G B C q hs L (toFar z₀.val) (toFar z.val)) ∧
      T.Nonempty ∧ H.toSimpleGraph.IsIndepSet T ∧
      (∀ a b : T, ∃ p : G.Walk a.val.val.val b.val.val.val,
        Even p.length ∧ p.length ≤ 4) ∧
      (∀ a : T, ∀ z : H.supp, z ∉ T →
        TPerfect.grading_earlier G B C q hs L (toFar a.val.val) (toFar z.val)) := by
  classical
  let F : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
      zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
        G.Adj u.val zF.val ∧ TPerfect.grading_earlier G B C q hs L u zF ∧
        TPerfect.gradingRouteParity G B C q hs L W P u =
          TPerfect.gradingRouteParity G B C q hs L W P zF}
  have hactive := opposite_active_budget G B C q hs L W P c hc hpotential
  change ((c + 1).toNat : ℕ∞) ≤ (G.induce F).chromaticNumber at hactive
  have hfin : (G.induce F).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.induce F).chromaticNumber_le_card
  have hnat : (c + 1).toNat ≤ (G.induce F).chromaticNumber.toNat := by
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hactive hfin
  have hpos : 0 < (G.induce F).chromaticNumber.toNat := by
    have hcpos : 0 < (c + 1).toNat := by omega
    omega
  obtain ⟨H, hH⟩ := exists_component_chromaticNumber_eq (G.induce F) hpos
  let : Fintype H.supp := Fintype.ofFinite _
  let far := fun z : H.supp =>
    (⟨z.val.val, by
      obtain ⟨a, ha, _⟩ := z.val.property
      exact ha ▸ a.property⟩ : {z : V // z ∈ C ∧ 5 < G.edist q z})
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
  refine ⟨H, z₀, H.connected_toSimpleGraph, hH ▸ hactive, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases eq_or_lt_of_le (hmin z (Finset.mem_univ z)) with heq | hlt
    · exact Or.inl (code_eq_of_lex_eq heq)
    · exact Or.inr (earlier_of_lex_lt hlt)
  · exact ⟨z₀, rfl⟩
  · apply H.toSimpleGraph.isIndepSet_iff.mpr
    intro a ha b hb _
    have hsame : TPerfect.same_grading_block G B C q hs L (far a) (far b) :=
      ha.trans hb.symm
    exact (TPerfect.grading_blocks G B C q hs L W (far a) (far b) hsame).1
  · intro a b
    exact (TPerfect.grading_blocks G B C q hs L W (far a.val) (far b.val)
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


/-- Joint supplies an actual active deletion component and a connected far
component, with its vertices later than the selected active fibre anchor. -/
theorem opposite_joint_far_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℤ) (hc : 2 ≤ c)
    (B C : Set V) (q : V)
    (hs : TPerfect.is_extension_setting G B C q)
    (L : TPerfect.GradingListing G C q hs.2.2.2)
    (W : TPerfect.GradingKeyWitnesses G B C q hs L)
    (P : TPerfect.GradingRoutePrefixes G B C q hs L)
    (hpotential : ((c + 3).toNat : ℕ∞) ≤ TPerfect.potential G C q) :
    let A : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
      zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
        G.Adj u.val zF.val ∧ TPerfect.grading_earlier G B C q hs L u zF ∧
        TPerfect.gradingRouteParity G B C q hs L W P u =
          TPerfect.gradingRouteParity G B C q hs L W P zF}
    ∃ w : {z : V // z ∈ C ∧ 5 < G.edist q z}, ∃ X D : Set V,
      w.val ∈ A ∧ X ⊆ A ∧ (G.induce X).Connected ∧ w.val ∉ X ∧
      (∃ x ∈ X, G.Adj w.val x) ∧
      (∀ x ∈ X, ∃ xF : {z : V // z ∈ C ∧ 5 < G.edist q z},
        xF.val = x ∧ TPerfect.grading_earlier G B C q hs L w xF) ∧
      D ⊆ X ∧ Disjoint D (TPerfect.closedBall G w.val 6) ∧
      (G.induce D).Connected ∧ (c.toNat : ℕ∞) ≤ (G.induce D).chromaticNumber := by
  classical
  let A : Set V := {z | ∃ zF : {z : V // z ∈ C ∧ 5 < G.edist q z},
      zF.val = z ∧ ∃ u : {z : V // z ∈ C ∧ 5 < G.edist q z},
        G.Adj u.val zF.val ∧ TPerfect.grading_earlier G B C q hs L u zF ∧
        TPerfect.gradingRouteParity G B C q hs L W P u =
          TPerfect.gradingRouteParity G B C q hs L W P zF}
  let toFar (z : A) : {z : V // z ∈ C ∧ 5 < G.edist q z} := ⟨z.val, by
    obtain ⟨a, ha, _⟩ := z.property
    exact ha ▸ a.property⟩
  obtain ⟨H, z₀, _, hchi, _, hne, hind, heven, hlate⟩ :=
    opposite_earliest_active G c hc B C q hs L W P hpotential
  let T : Set H.supp := {z | TPerfect.same_grading_block G B C q hs L
    (toFar z.val) (toFar z₀.val)}
  obtain ⟨qhat, K, hXconn, hwNX, hneigh, _, D, hDX, hDfar, hDconn, hDchi⟩ :=
    prescribed_joint_far_component G c hc hs.1 A H T hne hind heven hchi
  let X : Set V := (Subtype.val ∘ Subtype.val) '' K.supp
  let w := toFar qhat.val.val
  have hXA : X ⊆ A := by
    rintro x ⟨d, _, rfl⟩
    obtain ⟨s, _, hsd⟩ := d.val.property
    change d.val.val ∈ A
    exact hsd ▸ s.property
  have hXLater : ∀ x ∈ X, ∃ xF : {z : V // z ∈ C ∧ 5 < G.edist q z},
      xF.val = x ∧ TPerfect.grading_earlier G B C q hs L w xF := by
    rintro x ⟨d, _, rfl⟩
    obtain ⟨s, hsH, hsd⟩ := d.val.property
    let zH : H.supp := ⟨s, hsH⟩
    have he : prescribedInduceImageIso G A H.supp zH = d.val := Subtype.ext hsd
    have hn : zH ∉ T := by
      intro hz
      exact d.property ⟨zH, hz, he⟩
    exact ⟨toFar s, hsd, hlate qhat zH hn⟩
  exact ⟨w, X, D, qhat.val.val.property, hXA, hXconn, hwNX, hneigh,
    hXLater, hDX, hDfar, hDconn, hDchi⟩

end TPerfect.Internal
end
