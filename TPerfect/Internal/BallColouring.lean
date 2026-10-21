module

public import TPerfect.ClosedBall
import TPerfect.Internal.BallSeparation

/-! Reusing a colour when removing a parity-stable ball, from
the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Removing a ball whose two ambient-distance parity classes are stable costs
at most one colour, with a two-colour exception for an empty far part. -/
theorem chromaticNumber_le_max_two_of_ball_parity_indep {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (C : Set V) (q : V)
    (heven : G.IsIndepSet {x | x ∈ closedBall G q k ∧ Even (G.dist q x)})
    (hodd : G.IsIndepSet {x | x ∈ closedBall G q k ∧ Odd (G.dist q x)}) :
    (G.induce C).chromaticNumber ≤
      max 2 ((G.induce (C \ closedBall G q k)).chromaticNumber + 1) := by
  classical
  let F := C \ closedBall G q k
  let I : Set V := {x | x ∈ C ∩ closedBall G q k ∧ G.dist q x % 2 ≠ k % 2}
  have hstable {x y : V} (hx : x ∈ closedBall G q k)
      (hy : y ∈ closedBall G q k) (hp : G.dist q x % 2 = G.dist q y % 2) :
      ¬G.Adj x y := by
    intro hxy
    by_cases he : G.dist q x % 2 = 0
    · exact (G.isIndepSet_iff.mp heven) ⟨hx, Nat.even_iff.mpr he⟩
        ⟨hy, Nat.even_iff.mpr (hp ▸ he)⟩ (G.ne_of_adj hxy) hxy
    · have ho : G.dist q x % 2 = 1 := by omega
      exact (G.isIndepSet_iff.mp hodd) ⟨hx, Nat.odd_iff.mpr ho⟩
        ⟨hy, Nat.odd_iff.mpr (hp ▸ ho)⟩ (G.ne_of_adj hxy) hxy
  have hball {x : C} (hx : x.val ∉ F) : x.val ∈ closedBall G q k := by
    by_contra hb
    exact hx ⟨x.property, hb⟩
  have hsep : ∀ x ∈ I, ∀ y ∈ F, ¬G.Adj x y :=
    (ball_parity_separation G k C q).2.2
  by_cases hF : F.Nonempty
  · obtain ⟨xF, hxF⟩ := hF
    let n := (G.induce F).chromaticNumber.toNat
    obtain ⟨c⟩ := SimpleGraph.colorable_chromaticNumber_of_fintype (G.induce F)
    let colour : C → Option (Fin n) := fun x =>
      if hx : x.val ∈ F then some (c ⟨x.val, hx⟩)
      else if x.val ∈ I then some (c ⟨xF, hxF⟩) else none
    have valid {x y : C} (hxy : (G.induce C).Adj x y) : colour x ≠ colour y := by
      have hadj : G.Adj x.val y.val := hxy
      by_cases hx : x.val ∈ F <;> by_cases hy : y.val ∈ F
      · simp only [colour, dite_eq_left hx, dite_eq_left hy]
        intro heq
        exact c.valid (v := ⟨x.val, hx⟩) (w := ⟨y.val, hy⟩) hadj
          (Option.some.inj heq)
      · by_cases hyI : y.val ∈ I
        · exact False.elim (hsep y.val hyI x.val hx hadj.symm)
        · simp only [colour, dite_eq_left hx, dite_eq_right hy, ite_eq_right hyI,
            ne_eq, Option.some_ne_none, not_false_eq_true]
      · by_cases hxI : x.val ∈ I
        · exact False.elim (hsep x.val hxI y.val hy hadj)
        · simp only [colour, dite_eq_right hx, ite_eq_right hxI, dite_eq_left hy]
          exact fun heq => (Option.some_ne_none _) heq.symm
      · by_cases hxI : x.val ∈ I <;> by_cases hyI : y.val ∈ I
        · apply False.elim
          apply hstable (hball hx) (hball hy) _ hadj
          have hxp := hxI.2
          have hyp := hyI.2
          omega
        · simp only [colour, dite_eq_right hx, ite_eq_left hxI, dite_eq_right hy, ite_eq_right hyI,
            ne_eq, Option.some_ne_none, not_false_eq_true]
        · simp only [colour, dite_eq_right hx, ite_eq_right hxI, dite_eq_right hy, ite_eq_left hyI]
          exact fun heq => (Option.some_ne_none _) heq.symm
        · apply False.elim
          apply hstable (hball hx) (hball hy) _ hadj
          have hxp : G.dist q x.val % 2 = k % 2 := by
            by_contra hp
            exact hxI ⟨⟨x.property, hball hx⟩, hp⟩
          have hyp : G.dist q y.val % 2 = k % 2 := by
            by_contra hp
            exact hyI ⟨⟨y.property, hball hy⟩, hp⟩
          exact hxp.trans hyp.symm
    have hc : (G.induce C).Colorable (n + 1) := by
      simpa only [Fintype.card_option, Fintype.card_fin] using
        (SimpleGraph.Coloring.mk colour valid).colorable
    calc
      (G.induce C).chromaticNumber ≤ ((n + 1 : ℕ) : ℕ∞) := hc.chromaticNumber_le
      _ = (n : ℕ∞) + 1 := ENat.natCast_add n 1
      _ ≤ (G.induce F).chromaticNumber + 1 :=
        add_le_add (ENat.natCast_toNat_le_self _) (le_refl _)
      _ ≤ max 2 ((G.induce F).chromaticNumber + 1) := le_max_right _ _
  · have hc : (G.induce C).Colorable 2 := by
      refine ⟨SimpleGraph.Coloring.mk
        (fun x => (⟨G.dist q x.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
      intro x y hxy heq
      have hx : x.val ∉ F := fun hx => hF ⟨x.val, hx⟩
      have hy : y.val ∉ F := fun hy => hF ⟨y.val, hy⟩
      exact hstable (hball hx) (hball hy) (congrArg Fin.val heq) hxy
    exact hc.chromaticNumber_le.trans (le_max_left _ _)


/-- The Ball lemma, including its consequence above chromatic number two. -/
theorem chromaticNumber_le_max_two_and_sub_one_le_of_ball_parity_indep
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (C : Set V) (q : V)
    (heven : G.IsIndepSet {x | x ∈ closedBall G q k ∧ Even (G.dist q x)})
    (hodd : G.IsIndepSet {x | x ∈ closedBall G q k ∧ Odd (G.dist q x)}) :
    (G.induce C).chromaticNumber ≤
        max 2 ((G.induce (C \ closedBall G q k)).chromaticNumber + 1) ∧
      (3 ≤ (G.induce C).chromaticNumber →
        (G.induce C).chromaticNumber - 1 ≤
          (G.induce (C \ closedBall G q k)).chromaticNumber) := by
  have h := chromaticNumber_le_max_two_of_ball_parity_indep G k C q heven hodd
  refine ⟨h, ?_⟩
  intro hthree
  apply tsub_le_iff_right.mpr
  rcases le_max_iff.mp h with htwo | hfar
  · have hbad : (3 : ℕ∞) ≤ 2 := hthree.trans htwo
    norm_num at hbad
  · exact hfar

end TPerfect.Internal
end
