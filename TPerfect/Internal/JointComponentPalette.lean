module

public import TPerfect.ObservationBall
import TPerfect.Internal.BallSeparation
import TPerfect.Internal.JointComponentAnchors

/-! The component colouring recipe in the joint lemma, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Extend any supplied far-part colouring, reserving the last colour for the
in-ball class of the radius parity and colour zero for the other class. -/
theorem joint_component_palette {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k c : ℤ) (hk : 5 ≤ k) (hc : 2 ≤ c)
    (hodd : OddGirthAtLeast G (2*k+3).toNat)
    (S : Set V) (W : Set S)
    (K : ((G.induce S).induce Wᶜ).ConnectedComponent) (q : W)
    (_hanchor : ∃ z : ↥(Wᶜ), z ∈ K.supp ∧ G.Adj q.val.val z.val.val) :
    let R := (G.induce S).induce Wᶜ
    let F : Set ↥(Wᶜ) := {z | z ∈ K.supp ∧ z.val.val ∉ closedBall G q.val.val k.toNat}
    ∀ far : (R.induce F).Coloring (Fin (c-1).toNat),
    ∃ f : (R.induce K.supp).Coloring (Fin c.toNat),
      (∀ x : K.supp, x.val.val.val ∈ closedBall G q.val.val k.toNat →
        G.dist q.val.val x.val.val.val % 2 = k.toNat % 2 →
        (f x).val = c.toNat - 1) ∧
      (∀ x : K.supp, x.val.val.val ∈ closedBall G q.val.val k.toNat →
        G.dist q.val.val x.val.val.val % 2 ≠ k.toNat % 2 → (f x).val = 0) ∧
      (∀ x : K.supp, ∀ hx : x.val.val.val ∉ closedBall G q.val.val k.toNat,
        (f x).val = (far ⟨x.val, ⟨x.property, hx⟩⟩).val) := by
  classical
  dsimp only
  intro far
  have hb : (2*k+3).toNat = 2*k.toNat+3 := by omega
  obtain ⟨heven, hodd', _⟩ :=
    TPerfect.ball_parity_indep_and_chromatic_le_two G k.toNat q.val.val (hb ▸ hodd)
  have hstable {x y : V} (hx : x ∈ closedBall G q.val.val k.toNat)
      (hy : y ∈ closedBall G q.val.val k.toNat)
      (hp : G.dist q.val.val x % 2 = G.dist q.val.val y % 2) : ¬G.Adj x y := by
    intro hxy
    by_cases he : G.dist q.val.val x % 2 = 0
    · exact (G.isIndepSet_iff.mp heven) ⟨hx, Nat.even_iff.mpr he⟩
        ⟨hy, Nat.even_iff.mpr (hp ▸ he)⟩ hxy.ne hxy
    · have ho : G.dist q.val.val x % 2 = 1 := by omega
      exact (G.isIndepSet_iff.mp hodd') ⟨hx, Nat.odd_iff.mpr ho⟩
        ⟨hy, Nat.odd_iff.mpr (hp ▸ ho)⟩ hxy.ne hxy
  let C : Set V := {v | ∃ z : ↥(Wᶜ), z ∈ K.supp ∧ z.val.val = v}
  have hsep (x y : K.supp) (hx : x.val.val.val ∈ closedBall G q.val.val k.toNat)
      (hp : G.dist q.val.val x.val.val.val % 2 ≠ k.toNat % 2)
      (hy : y.val.val.val ∉ closedBall G q.val.val k.toNat) :
      ¬G.Adj x.val.val.val y.val.val.val :=
    (ball_parity_separation G k.toNat C q.val.val).2.2
      x.val.val.val ⟨⟨⟨x.val, x.property, rfl⟩, hx⟩, hp⟩
      y.val.val.val ⟨⟨y.val, y.property, rfl⟩, hy⟩
  have hcast : (c-1).toNat ≤ c.toNat := by omega
  let colour : K.supp → Fin c.toNat := fun x =>
    if hx : x.val.val.val ∈ closedBall G q.val.val k.toNat then
      if G.dist q.val.val x.val.val.val % 2 = k.toNat % 2 then
        ⟨c.toNat - 1, by omega⟩
      else ⟨0, by omega⟩
    else Fin.castLE hcast (far ⟨x.val, ⟨x.property, hx⟩⟩)
  have valid {x y : K.supp}
      (hxy : (((G.induce S).induce Wᶜ).induce K.supp).Adj x y) :
      colour x ≠ colour y := by
    have hadj : G.Adj x.val.val.val y.val.val.val := hxy
    by_cases hx : x.val.val.val ∈ closedBall G q.val.val k.toNat <;>
      by_cases hy : y.val.val.val ∈ closedBall G q.val.val k.toNat
    · by_cases hpx : G.dist q.val.val x.val.val.val % 2 = k.toNat % 2 <;>
        by_cases hpy : G.dist q.val.val y.val.val.val % 2 = k.toNat % 2
      · exact False.elim (hstable hx hy (hpx.trans hpy.symm) hadj)
      · simp only [colour, dite_eq_left hx, dite_eq_left hy, ite_eq_left hpx, ite_eq_right hpy]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      · simp only [colour, dite_eq_left hx, dite_eq_left hy, ite_eq_right hpx, ite_eq_left hpy]
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      · exact False.elim (hstable hx hy (by omega) hadj)
    · by_cases hpx : G.dist q.val.val x.val.val.val % 2 = k.toNat % 2
      · simp only [colour, dite_eq_left hx, dite_eq_right hy, ite_eq_left hpx]
        intro heq
        have hv := congrArg Fin.val heq
        have hlt := (far ⟨y.val, ⟨y.property, hy⟩⟩).isLt
        dsimp only [Fin.castLE] at hv
        omega
      · exact False.elim (hsep x y hx hpx hy hadj)
    · by_cases hpy : G.dist q.val.val y.val.val.val % 2 = k.toNat % 2
      · simp only [colour, dite_eq_right hx, dite_eq_left hy, ite_eq_left hpy]
        intro heq
        have hv := congrArg Fin.val heq
        have hlt := (far ⟨x.val, ⟨x.property, hx⟩⟩).isLt
        dsimp only [Fin.castLE] at hv
        omega
      · exact False.elim (hsep y x hy hpy hx hadj.symm)
    · simp only [colour, dite_eq_right hx, dite_eq_right hy]
      intro heq
      exact far.valid (v := ⟨x.val, ⟨x.property, hx⟩⟩)
        (w := ⟨y.val, ⟨y.property, hy⟩⟩) hadj (Fin.castLE_injective hcast heq)
  refine ⟨SimpleGraph.Coloring.mk colour valid, ?_, ?_, ?_⟩
  · intro x hx hp
    change (colour x).val = _
    simp only [colour, dite_eq_left hx, ite_eq_left hp]
  · intro x hx hp
    change (colour x).val = _
    simp only [colour, dite_eq_left hx, ite_eq_right hp]
  · intro x hx
    change (colour x).val = _
    simp only [colour, dite_eq_right hx]
    rfl

/-- Choose the component anchors using the audited anchor theorem, and retain
those same anchors for each component's complete colouring recipe. -/
theorem joint_component_anchors_with_palette {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k c : ℤ) (hk : 5 ≤ k) (hc : 2 ≤ c)
    (hodd : OddGirthAtLeast G (2*k+3).toNat)
    (S : Set V) (hconn : (G.induce S).Connected)
    (W : Set S) (hne : W.Nonempty) (hind : (G.induce S).IsIndepSet W)
    (hchi : ((c + 1).toNat : ℕ∞) ≤ (G.induce S).chromaticNumber) :
    let R := (G.induce S).induce Wᶜ
    ∃ q : R.ConnectedComponent → W,
      (∀ K, ∃ z : ↥(Wᶜ), z ∈ K.supp ∧ G.Adj (q K).val.val z.val.val) ∧
      ∀ K : R.ConnectedComponent,
        let F : Set ↥(Wᶜ) :=
          {z | z ∈ K.supp ∧ z.val.val ∉ closedBall G (q K).val.val k.toNat}
        ∀ far : (R.induce F).Coloring (Fin (c-1).toNat),
        ∃ f : (R.induce K.supp).Coloring (Fin c.toNat),
          (∀ x : K.supp, x.val.val.val ∈ closedBall G (q K).val.val k.toNat →
            G.dist (q K).val.val x.val.val.val % 2 = k.toNat % 2 →
            (f x).val = c.toNat - 1) ∧
          (∀ x : K.supp, x.val.val.val ∈ closedBall G (q K).val.val k.toNat →
            G.dist (q K).val.val x.val.val.val % 2 ≠ k.toNat % 2 → (f x).val = 0) ∧
          (∀ x : K.supp, ∀ hx : x.val.val.val ∉ closedBall G (q K).val.val k.toNat,
            (f x).val = (far ⟨x.val, ⟨x.property, hx⟩⟩).val) := by
  obtain ⟨q, hq⟩ := (joint_component_anchors G c hc S hconn W hne hind hchi).2.2
  refine ⟨q, hq, ?_⟩
  intro K
  exact joint_component_palette G k c hk hc hodd S W K (q K) (hq K)

end TPerfect.Internal
