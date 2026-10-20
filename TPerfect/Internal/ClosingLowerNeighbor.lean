module

public import TPerfect.RopeSetting
import TPerfect.Internal.GradingMinima
import TPerfect.Internal.RopeLevelSeparation
import TPerfect.Internal.OddClosedWalk

/-! Lower covering neighbours in Closing, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The actual covering vertex has a neighbour one level below it, anticomplete
to the top-level remainder. All containment inputs are discharged by Closing setup. -/
theorem closing_lower_neighbor {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (hrope : is_rope_setting G X o s Cstar Bstar q1)
    (B C : Set V) (q b : V) (hB : B ⊆ Bstar)
    (hCq : C ∪ {q} ⊆ Cstar) (hb : b ∈ B) :
    ∃ a2 : V,
      a2 ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1} ∧
      G.Adj a2 b ∧ ∀ z ∈ C ∪ {q}, ¬ G.Adj a2 z := by
  have hsetting := hrope
  obtain ⟨hg, hconn, hs, hcomp, hBstar, hq1, hqC⟩ := hrope
  have hbL := hB hb
  rw [hBstar] at hbL
  obtain ⟨bX, hbX, hbval⟩ := hbL
  obtain ⟨aX, hab, haL⟩ := grading_predecessor (G.induce X) hconn o bX
    (by rw [hbX]; omega)
  have ha2 : aX.val ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1} :=
    ⟨aX, by change (G.induce X).dist o aX = s - 1; rw [haL, hbX], rfl⟩
  refine ⟨aX.val, ha2, hbval ▸ hab, ?_⟩
  intro z hz
  have hzL : z ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s + 1} := by
    obtain ⟨D, hD⟩ := hcomp
    have hzC := hCq hz
    rw [← hD] at hzC
    obtain ⟨zD, _, rfl⟩ := hzC
    exact zD.property
  exact rope_level_separation G X o s Cstar Bstar q1 hsetting (s - 1) (s + 1)
    (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega) aX.val ha2 z hzL

/-- A lower neighbour of one covering endpoint cannot meet a covering vertex
at the other endpoint of the allowed edge: otherwise there is an odd closed walk of length five. -/
theorem closing_lower_neighbor_avoids_other_cover {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hg : OddGirthAtLeast G 15)
    (a2 b z u v : V) (hab : G.Adj a2 b) (hbv : G.Adj b v)
    (hzu : G.Adj z u) (huv : G.Adj u v) : ¬ G.Adj a2 z := by
  intro haz
  let w : G.Walk a2 a2 := .cons haz (.cons hzu (.cons huv (.cons hbv.symm
    (.cons hab.symm .nil))))
  have hl : w.length = 5 := by rfl
  have ho : Odd w.length := by rw [hl]; decide
  obtain ⟨x, c, hc, hoc, hle⟩ := exists_odd_cycle_le_of_odd_closed_walk G w ho
  have hbound := hg x c hc hoc
  omega

end TPerfect.Internal
end
