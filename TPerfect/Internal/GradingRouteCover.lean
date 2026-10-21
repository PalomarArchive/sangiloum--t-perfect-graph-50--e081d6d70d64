/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRetainedCover
public import TPerfect.GradingEarlier
import TPerfect.GradingLater

public section
namespace TPerfect.Internal

/-- Every covering neighbour of a later vertex is retained, so the retained set covers
the later vertices (Route-to-a-vertex clause (a)). -/
theorem grading_route_cover {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    let Z : Set V := {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
      wF.val = w ∧ grading_earlier G B C q hs L z wF}
    let Bz := gradingRetainedCover G B C q hs L z
    (∀ w ∈ Z, ∀ b ∈ B, G.Adj b w → b ∈ Bz) ∧ covers G Bz Z := by
  classical
  dsimp only
  have hretained : ∀ w ∈ {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
      wF.val = w ∧ grading_earlier G B C q hs L z wF},
      ∀ b ∈ B, G.Adj b w → b ∈ gradingRetainedCover G B C q hs L z := by
    rintro w ⟨wF, rfl, hearlier⟩ b hb hadj
    by_cases hp : is_plain G B C q hs z
    · rw [gradingRetainedCover, dite_eq_left hp]
      exact ⟨hb, ((grading_later_vertices G B C q hs L z).1 hp wF hearlier).2.2
        b hb hadj⟩
    · rw [gradingRetainedCover, dite_eq_right hp]
      exact ⟨hb, ((grading_later_vertices G B C q hs L z).2 hp wF hearlier).2.2
        b hb hadj⟩
  refine ⟨hretained, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro b hb ⟨wF, rfl, _⟩
    have hbB : wF.val ∈ B := by
      by_cases hp : is_plain G B C q hs z
      · rw [gradingRetainedCover, dite_eq_left hp] at hb
        exact hb.1
      · rw [gradingRetainedCover, dite_eq_right hp] at hb
        exact hb.1
    exact Set.disjoint_left.mp hs.2.2.1.1 hbB wF.property.1
  · rintro w hw
    obtain ⟨wF, rfl, hearlier⟩ := hw
    obtain ⟨b, hb, hadj⟩ := hs.2.2.1.2 wF.val wF.property.1
    exact ⟨b, hretained wF.val ⟨wF, rfl, hearlier⟩ b hb hadj, hadj⟩

end TPerfect.Internal
end
