/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.PrescribedEarliestBlock
public import TPerfect.Internal.PrescribedJointFarComponent
public import TPerfect.GradingRouteToVertex
public import TPerfect.GradingRoutes
import TPerfect.Internal.GradingKeyWitnessFamilyExistence
import TPerfect.Internal.GradingRoutePrefixChoices

/-! Laterness transport and the initial route in the prescribed construction,
the source manuscript. All routes use one fixed listing and choice families. -/

public section
namespace TPerfect.Internal
open TPerfect

/-- The literal image of the same Joint deletion component is later than the
original fibre anchor. The local laterness input is the earliest-block output. -/
theorem prescribed_joint_component_subset_later {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (H : (G.induce (C \ closedBall G q 5)).ConnectedComponent)
    (U : Set H.supp)
    (hlate : ∀ a : U, ∀ z : H.supp, z ∉ U →
      grading_earlier G B C q hs L
        ⟨a.val.val.val, a.val.val.property.1, lt_of_not_ge a.val.val.property.2⟩
        ⟨z.val.val, z.val.property.1, lt_of_not_ge z.val.property.2⟩)
    (qhat : U)
    (K : ((G.induce (Subtype.val '' H.supp)).induce
      (prescribedInduceImageIso G (C \ closedBall G q 5) H.supp '' U)ᶜ).ConnectedComponent) :
    (Subtype.val ∘ Subtype.val) '' K.supp ⊆
      {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
        wF.val = w ∧ grading_earlier G B C q hs L
          ⟨qhat.val.val.val, qhat.val.val.property.1,
            lt_of_not_ge qhat.val.val.property.2⟩ wF} := by
  rintro x ⟨d, _, rfl⟩
  obtain ⟨s, hsH, hsd⟩ := d.val.property
  let zH : H.supp := ⟨s, hsH⟩
  have he : prescribedInduceImageIso G (C \ closedBall G q 5) H.supp zH = d.val :=
    Subtype.ext hsd
  have hn : zH ∉ U := by
    intro hz
    exact d.property ⟨zH, hz, he⟩
  exact ⟨⟨s.val, s.property.1, lt_of_not_ge s.property.2⟩, hsd,
    hlate qhat zH hn⟩

/-- Restrict the sealed route facts to a subset of the actual later set. Both
fields of covering, induced pathness, and the fixed keyed witness are retained. -/
theorem prescribed_initial_route_of_subset_later {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (A : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (X : Set V)
    (hXZ : X ⊆ {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
      wF.val = w ∧ grading_earlier G B C q hs L z wF}) :
    let R := gradingRoute G B C q hs L A P z
    let Bz := gradingRetainedCover G B C q hs L z
    R.IsPath ∧ R.toSubgraph.IsInduced ∧
    ((∀ w ∈ X, ∀ b ∈ B, G.Adj b w → b ∈ Bz) ∧ covers G Bz X) ∧
    (∀ w ∈ X, ∀ x ∈ ({v : V | v ∈ R.support} \ {z.val}), ¬ G.Adj w x) ∧
    (∀ b ∈ Bz, ∀ x ∈ ({v : V | v ∈ R.support} \ closedBall G z.val 2), ¬ G.Adj b x) ∧
    ({v : V | v ∈ R.support} ∩ X = ∅) ∧
    (is_plain G B C q hs z → {v : V | v ∈ R.support} \ (C ∪ {q}) = ∅) ∧
    ((hk : is_keyed G B C q hs z) →
      let b := keyWitness G B C q hs L A z hk
      ({v : V | v ∈ R.support} \ (C ∪ {q}) = {b}) ∧
        b ∈ (G.neighborSet z.val ∩ B) \ (Bz ∪ closedBall G q 4)) ∧ q ∉ Bz := by
  obtain ⟨⟨hBn, hc⟩, ha, hb, hl, _, hq⟩ := grading_route_to_vertex G B C q hs L A P z
  obtain ⟨hp, hi, _, _⟩ := grading_routes G B C q hs L A P z
  refine ⟨hp, hi, ⟨fun w hw => hBn w (hXZ hw),
    ⟨hc.1.mono_right hXZ, fun x hx => hc.2 x (hXZ hx)⟩⟩,
    fun w hw => ha w (hXZ hw), hb, ?_, hl.2.1, hl.2.2, hq⟩
  ext x
  constructor
  · intro hx
    have hxZ : x ∈ {v : V | v ∈ (gradingRoute G B C q hs L A P z).support} ∩
      {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
        wF.val = w ∧ grading_earlier G B C q hs L z wF} := ⟨hx.1, hXZ hx.2⟩
    rw [hl.1] at hxZ
    exact hxZ
  · intro hx
    exact hx.elim


/-- Produce Step 1 from the original extension setting and potential bound.
The earliest-block laterness and the subset condition are discharged internally;
`qhat`, `K`, `X`, and all route choices are shared throughout the conclusion. -/
theorem prescribed_initial_route {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℤ) (hc : 2 ≤ c)
    (B C : Set V) (q : V) (hs : is_extension_setting G B C q)
    (hpotential : ((c + 1).toNat : ℕ∞) ≤ potential G C q)
    (L : GradingListing G C q hs.2.2.2) :
    let F := C \ closedBall G q 5
    let toFar : F → {z : V // z ∈ C ∧ 5 < G.edist q z} :=
      fun z => ⟨z.val, z.property.1, lt_of_not_ge z.property.2⟩
    ∃ H : (G.induce F).ConnectedComponent, ∃ z₀ : H.supp,
      let U : Set H.supp :=
        {z | same_grading_block G B C q hs L (toFar z.val) (toFar z₀.val)}
      let S := Subtype.val '' H.supp
      let U' := prescribedInduceImageIso G F H.supp '' U
      ∃ qhat : U, ∃ K : ((G.induce S).induce U'ᶜ).ConnectedComponent,
      ∃ A : GradingKeyWitnesses G B C q hs L,
      ∃ P : GradingRoutePrefixes G B C q hs L,
        let X := (Subtype.val ∘ Subtype.val) '' K.supp
        let z := toFar qhat.val.val
        let R := gradingRoute G B C q hs L A P z
        let Bz := gradingRetainedCover G B C q hs L z
        (G.induce X).Connected ∧ z.val ∉ X ∧
        (∃ x ∈ X, G.Adj z.val x) ∧
        (c.toNat : ℕ∞) ≤ (G.induce (X \ closedBall G z.val 6)).chromaticNumber ∧
        (∃ D : Set V, D ⊆ X ∧ Disjoint D (closedBall G z.val 6) ∧
          (G.induce D).Connected ∧ (c.toNat : ℕ∞) ≤ (G.induce D).chromaticNumber) ∧
        X ⊆ {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
          wF.val = w ∧ grading_earlier G B C q hs L z wF} ∧
        R.IsPath ∧ R.toSubgraph.IsInduced ∧
        ((∀ w ∈ X, ∀ b ∈ B, G.Adj b w → b ∈ Bz) ∧ covers G Bz X) ∧
        (∀ w ∈ X, ∀ x ∈ ({v : V | v ∈ R.support} \ {z.val}), ¬ G.Adj w x) ∧
        (∀ b ∈ Bz, ∀ x ∈ ({v : V | v ∈ R.support} \ closedBall G z.val 2),
          ¬ G.Adj b x) ∧
        ({v : V | v ∈ R.support} ∩ X = ∅) ∧
        (is_plain G B C q hs z → {v : V | v ∈ R.support} \ (C ∪ {q}) = ∅) ∧
        ((hk : is_keyed G B C q hs z) →
          let b := keyWitness G B C q hs L A z hk
          ({v : V | v ∈ R.support} \ (C ∪ {q}) = {b}) ∧
            b ∈ (G.neighborSet z.val ∩ B) \ (Bz ∪ closedBall G q 4)) ∧ q ∉ Bz := by
  classical
  obtain ⟨H, z₀, _, hchi, _, hne, hind, heven, hlate⟩ :=
    prescribed_earliest_block G c hc B C q hs hpotential L
  let F := C \ closedBall G q 5
  let toFar : F → {z : V // z ∈ C ∧ 5 < G.edist q z} :=
    fun z => ⟨z.val, z.property.1, lt_of_not_ge z.property.2⟩
  let U : Set H.supp :=
    {z | same_grading_block G B C q hs L (toFar z.val) (toFar z₀.val)}
  obtain ⟨qhat, K, hconn, hqX, hneigh, hfar, hD⟩ :=
    prescribed_joint_far_component G c hc hs.1 F H U hne hind heven hchi
  let X := (Subtype.val ∘ Subtype.val) '' K.supp
  have hXZ := prescribed_joint_component_subset_later G B C q hs L H U hlate qhat K
  obtain ⟨A⟩ := nonempty_grading_key_witnesses G B C q hs L
  obtain ⟨P⟩ := nonempty_grading_route_prefixes G B C q hs L
  exact ⟨H, z₀, qhat, K, A, P, hconn, hqX, hneigh, hfar, hD, hXZ,
    prescribed_initial_route_of_subset_later G B C q hs L A P
      (toFar qhat.val.val) X hXZ⟩

end TPerfect.Internal
end
