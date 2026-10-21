/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.Joint
import TPerfect.Internal.NestedInduceChromatic
import TPerfect.Internal.GeneralComponentChoice

/-! Conditional Joint application and ambient far-component selection for
the prescribed-parity construction, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Flatten two induced carriers through their literal ambient image. -/
@[expose] noncomputable def prescribedInduceImageIso {V : Type*} (G : SimpleGraph V) (A : Set V) (B : Set A) :
    (G.induce A).induce B ≃g G.induce (Subtype.val '' B) := by
  let f : B → Subtype.val '' B := fun x =>
    ⟨x.val.val, Set.mem_image_of_mem Subtype.val x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : Subtype.val '' B => z.val) h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact { Equiv.ofBijective f hf with map_rel_iff' := by intro a b; rfl }

/-- Transport the component and fibre facts while keeping walks in the ambient graph. -/
theorem prescribed_component_image_facts {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Set V)
    (H : (G.induce F).ConnectedComponent) (W : Set H.supp)
    (hne : W.Nonempty) (hind : H.toSimpleGraph.IsIndepSet W)
    (heven : ∀ a b : W, ∃ p : G.Walk a.val.val.val b.val.val.val,
      Even p.length ∧ p.length ≤ 4) :
    let S := Subtype.val '' H.supp
    let e := prescribedInduceImageIso G F H.supp
    let W' : Set S := e '' W
    (G.induce S).Connected ∧ W'.Nonempty ∧
      (G.induce S).IsIndepSet W' ∧
      (∀ a b : W', ∃ p : G.Walk a.val.val b.val.val,
        Even p.length ∧ p.length ≤ 4) := by
  classical
  dsimp only
  let e := prescribedInduceImageIso G F H.supp
  refine ⟨e.connected_iff.mp H.connected_toSimpleGraph, hne.image e, ?_, ?_⟩
  · apply (G.induce (Subtype.val '' H.supp)).isIndepSet_iff.mpr
    rintro a ⟨a₀, ha₀, rfl⟩ b ⟨b₀, hb₀, rfl⟩ hne
    have hn : a₀ ≠ b₀ := fun h => hne (congrArg e h)
    exact fun h => (hind ha₀ hb₀ hn) (e.map_rel_iff.mp h)
  · rintro ⟨a, a₀, ha₀, rfl⟩ ⟨b, b₀, hb₀, rfl⟩
    exact heven ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩

/-- Select a maximum-chromatic component from the ambient image of the Joint far set. -/
theorem prescribed_far_component_of_joint_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℤ)
    (hc : 2 ≤ c) (S : Set V) (W : Set S)
    (K : ((G.induce S).induce Wᶜ).ConnectedComponent) (qhat : W)
    (hchi : (c.toNat : ℕ∞) ≤
      (((G.induce S).induce Wᶜ).induce {z | z ∈ K.supp ∧
        z.val.val ∉ closedBall G qhat.val.val 6}).chromaticNumber) :
    ∃ D : Set V, D ⊆ (Subtype.val ∘ Subtype.val) '' K.supp ∧
      Disjoint D (closedBall G qhat.val.val 6) ∧
      (G.induce D).Connected ∧ (c.toNat : ℕ∞) ≤ (G.induce D).chromaticNumber := by
  classical
  let R := (G.induce S).induce Wᶜ
  let Y : Set ↥(Wᶜ) := {z | z ∈ K.supp ∧ z.val.val ∉ closedBall G qhat.val.val 6}
  let YS : Set S := Subtype.val '' Y
  let YV : Set V := Subtype.val '' YS
  have hYchi : (c.toNat : ℕ∞) ≤ (G.induce YV).chromaticNumber := by
    calc
      (c.toNat : ℕ∞) ≤ (R.induce Y).chromaticNumber := hchi
      _ = ((G.induce S).induce YS).chromaticNumber := chromaticNumber_nested_induce (G.induce S) Wᶜ Y
      _ = (G.induce YV).chromaticNumber := chromaticNumber_nested_induce G S YS
  have hfin : (G.induce YV).chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (G.induce YV).chromaticNumber_le_card
  have hnat : c.toNat ≤ (G.induce YV).chromaticNumber.toNat := by
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hYchi hfin
  obtain ⟨CD, hCD⟩ := exists_component_chromaticNumber_eq (G.induce YV) (by omega)
  let D : Set V := Subtype.val '' CD.supp
  refine ⟨D, ?_, ?_, (prescribedInduceImageIso G YV CD.supp).connected_iff.mp CD.connected_toSimpleGraph, ?_⟩
  · rintro v ⟨d, hd, rfl⟩
    obtain ⟨s, hs, hsd⟩ := d.property
    obtain ⟨z, hz, hzs⟩ := hs
    exact ⟨z, hz.1, (congrArg Subtype.val hzs).trans hsd⟩
  · apply Set.disjoint_left.mpr
    rintro v ⟨d, hd, rfl⟩ hv
    obtain ⟨s, hs, hsd⟩ := d.property
    obtain ⟨z, hz, hzs⟩ := hs
    apply hz.2
    simpa only [hzs, hsd] using hv
  · calc
      (c.toNat : ℕ∞) ≤ (G.induce YV).chromaticNumber := hYchi
      _ = CD.toSimpleGraph.chromaticNumber := hCD.symm
      _ = (G.induce D).chromaticNumber := chromaticNumber_nested_induce G YV CD.supp

/-- Apply Joint at radius six to the faithful ambient image of the component. -/
theorem prescribed_joint_component_image {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℤ)
    (hc : 2 ≤ c) (hodd : OddGirthAtLeast G 15) (F : Set V)
    (H : (G.induce F).ConnectedComponent) (W : Set H.supp)
    (hne : W.Nonempty) (hind : H.toSimpleGraph.IsIndepSet W)
    (heven : ∀ a b : W, ∃ p : G.Walk a.val.val.val b.val.val.val,
      Even p.length ∧ p.length ≤ 4)
    (hchi : ((c+1).toNat : ℕ∞) ≤ H.toSimpleGraph.chromaticNumber) :
    let S := Subtype.val '' H.supp
    let W' := prescribedInduceImageIso G F H.supp '' W
    let R := (G.induce S).induce W'ᶜ
    ∃ K : R.ConnectedComponent, ∃ qhat : W',
      (∃ z : ↥(W'ᶜ), z ∈ K.supp ∧ G.Adj qhat.val.val z.val.val) ∧
      (c.toNat : ℕ∞) ≤
        (R.induce {z | z ∈ K.supp ∧ z.val.val ∉ closedBall G qhat.val.val 6}).chromaticNumber := by
  classical
  dsimp only
  obtain ⟨hconn, hne', hind', heven'⟩ := prescribed_component_image_facts G F H W hne hind heven
  apply joint G 6 c (by norm_num) hc (by simpa using hodd)
    (Subtype.val '' H.supp) hconn (prescribedInduceImageIso G F H.supp '' W) hne' hind' heven'
  exact (chromaticNumber_nested_induce G F H.supp) ▸ hchi

/-- Flatten the deletion component and its far set into the original ambient graph. -/
theorem prescribed_joint_image_connected_and_far_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (W : Set S) (K : ((G.induce S).induce Wᶜ).ConnectedComponent) (qhat : W) :
    let X := (Subtype.val ∘ Subtype.val) '' K.supp
    let Y := {z : ↥(Wᶜ) | z ∈ K.supp ∧ z.val.val ∉ closedBall G qhat.val.val 6}
    (G.induce X).Connected ∧
      Subtype.val '' (Subtype.val '' Y) = X \ closedBall G qhat.val.val 6 := by
  classical
  dsimp only
  have hX : (G.induce (Subtype.val '' (Subtype.val '' K.supp))).Connected :=
    (prescribedInduceImageIso G S (Subtype.val '' K.supp)).connected_iff.mp
      ((prescribedInduceImageIso (G.induce S) Wᶜ K.supp).connected_iff.mp K.connected_toSimpleGraph)
  refine ⟨?_, ?_⟩
  · convert hX using 2 <;> ext v <;> simp only [Set.mem_image, Function.comp_apply] <;> aesop
  · ext v
    constructor
    · rintro ⟨s, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hz.1, rfl⟩, hz.2⟩
    · rintro ⟨⟨z, hz, rfl⟩, hfar⟩
      exact ⟨z.val, ⟨z, ⟨hz, hfar⟩, rfl⟩, rfl⟩


/-- The Joint application and far-component selection for the actual earliest-block
component and fibre. The returned anchor lies in the original fibre, and `X` is
literally the ambient image of the same deletion component supplied by Joint.
These are conditional internal source steps at the source manuscript. -/
theorem prescribed_joint_far_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : ℤ) (hc : 2 ≤ c) (hodd : OddGirthAtLeast G 15)
    (F : Set V) (H : (G.induce F).ConnectedComponent) (W : Set H.supp)
    (hne : W.Nonempty) (hind : H.toSimpleGraph.IsIndepSet W)
    (heven : ∀ a b : W, ∃ p : G.Walk a.val.val.val b.val.val.val,
      Even p.length ∧ p.length ≤ 4)
    (hchi : ((c + 1).toNat : ℕ∞) ≤ H.toSimpleGraph.chromaticNumber) :
    let S := Subtype.val '' H.supp
    let W' := prescribedInduceImageIso G F H.supp '' W
    ∃ qhat : W, ∃ K : ((G.induce S).induce W'ᶜ).ConnectedComponent,
      let X := (Subtype.val ∘ Subtype.val) '' K.supp
      (G.induce X).Connected ∧ qhat.val.val.val ∉ X ∧
      (∃ x ∈ X, G.Adj qhat.val.val.val x) ∧
      (c.toNat : ℕ∞) ≤ (G.induce (X \ closedBall G qhat.val.val.val 6)).chromaticNumber ∧
      ∃ D : Set V, D ⊆ X ∧ Disjoint D (closedBall G qhat.val.val.val 6) ∧
        (G.induce D).Connected ∧ (c.toNat : ℕ∞) ≤ (G.induce D).chromaticNumber := by
  classical
  dsimp only
  let S := Subtype.val '' H.supp
  let e := prescribedInduceImageIso G F H.supp
  let W' : Set S := e '' W
  obtain ⟨K, q, hneigh, hfar⟩ :=
    prescribed_joint_component_image G c hc hodd F H W hne hind heven hchi
  obtain ⟨a, ha, hea⟩ := q.property
  let qhat : W := ⟨a, ha⟩
  have hq : q.val.val = qhat.val.val.val := (congrArg Subtype.val hea).symm
  obtain ⟨hconn, heq⟩ := prescribed_joint_image_connected_and_far_eq G S W' K q
  obtain ⟨D, hDX, hDfar, hDconn, hDchi⟩ :=
    prescribed_far_component_of_joint_bound G c hc S W' K q hfar
  refine ⟨qhat, K, hconn, ?_, ?_, ?_, D, hDX, ?_, hDconn, hDchi⟩
  · rintro ⟨z, hz, hza⟩
    have hzq : z.val = q.val := Subtype.ext (hza.trans hq.symm)
    exact z.property (hzq ▸ q.property)
  · obtain ⟨z, hz, hadj⟩ := hneigh
    exact ⟨z.val.val, ⟨z, hz, rfl⟩, hq ▸ hadj⟩
  · have htransport := hfar
    rw [chromaticNumber_nested_induce (G.induce S) W'ᶜ,
      chromaticNumber_nested_induce G S, heq, hq] at htransport
    exact htransport
  · exact hq ▸ hDfar

end TPerfect.Internal
end
