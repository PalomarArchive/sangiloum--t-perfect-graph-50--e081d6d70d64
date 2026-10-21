/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingRouteToVertex

/-! Uniform per-path verification for Allowed edge, the source manuscript.
The common-cover inclusion is supplied by `grading_exists_later_common_cover_of_adj`;
the support inclusion is supplied by the actual route-pair construction. -/

public section
namespace TPerfect.Internal
open SimpleGraph

private theorem allowed_edge_ball_move {V : Type*} [Fintype V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) (r : ℕ) :
    closedBall G a r ⊆ closedBall G b (r + 1) := by
  intro x hx
  change G.edist b x ≤ ((r + 1 : ℕ) : ℕ∞)
  calc
    G.edist b x ≤ G.edist b a + G.edist a x := G.edist_triangle
    _ ≤ 1 + (r : ℕ∞) := add_le_add (le_of_eq (G.edist_eq_one_iff_adj.mpr hab.symm)) hx
    _ = ((r + 1 : ℕ) : ℕ∞) := by
      simp only [ENat.natCast_add, ENat.natCast_one]
      exact add_comm _ _

/-- Every path supported on the two fixed routes has the extension's domain and
separation properties for a retained cover contained in both endpoint covers. -/
theorem allowed_edge_extension_path {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (he : gradingAllowedEdge G B C q hs L W P u v)
    (U : Set V) (hUfar : ∀ z ∈ U, z ∈ C ∧ 5 < G.edist q z)
    (hUlater : ∀ (z : V) (hz : z ∈ U),
      grading_earlier G B C q hs L u ⟨z, hUfar z hz⟩ ∧
      grading_earlier G B C q hs L v ⟨z, hUfar z hz⟩)
    (huU : ∀ z ∈ U, ¬ G.Adj u.val z)
    (w₀ : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hcover : gradingRetainedCover G B C q hs L w₀ ⊆
      gradingRetainedCover G B C q hs L u ∩ gradingRetainedCover G B C q hs L v)
    (Q : G.Walk q v.val)
    (hQ : ∀ x ∈ Q.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
      x ∈ (gradingRoute G B C q hs L W P v).support) :
    let B' := gradingRetainedCover G B C q hs L w₀
    (∀ x ∈ Q.support, x ∈ (C \ U) ∪ (B \ B') ∪ {q}) ∧
    (∀ b ∈ B', ∀ x ∈ Q.support, x ∉ closedBall G v.val 3 → ¬ G.Adj b x) ∧
    (∀ x ∈ Q.support,
      x ∈ C ∪ {q} ∪ ((B ∩ closedBall G v.val 2) \ closedBall G q 4)) ∧
    (∀ c ∈ U, ∀ x ∈ Q.support, x ≠ v.val → ¬ G.Adj c x) := by
  classical
  dsimp only
  let Z (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Set V :=
    {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
      wF.val = w ∧ grading_earlier G B C q hs L z wF}
  have hZu : U ⊆ Z u := fun x hx => ⟨⟨x, hUfar x hx⟩, rfl, (hUlater x hx).1⟩
  have hZv : U ⊆ Z v := fun x hx => ⟨⟨x, hUfar x hx⟩, rfl, (hUlater x hx).2⟩
  have hru := grading_route_to_vertex G B C q hs L W P u
  have hrv := grading_route_to_vertex G B C q hs L W P v
  have houtside : ∀ (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) (x : V),
      x ∈ (gradingRoute G B C q hs L W P z).support → x ∉ C ∪ {q} →
      G.Adj z.val x ∧ x ∈ B ∧ x ∉ gradingRetainedCover G B C q hs L z ∧
        x ∉ closedBall G q 4 := by
    intro z x hx hCq
    have hr := grading_route_to_vertex G B C q hs L W P z
    have hmem : x ∈ {a | a ∈ (gradingRoute G B C q hs L W P z).support} \ (C ∪ {q}) :=
      ⟨hx, hCq⟩
    by_cases hp : is_plain G B C q hs z
    · rw [(hr.2.2.2.1).2.1 hp] at hmem
      exact hmem.elim
    · obtain ⟨heq, hw⟩ := (hr.2.2.2.1).2.2 hp
      rw [heq, Set.mem_singleton_iff] at hmem
      subst x
      exact ⟨hw.1.1, hw.1.2, fun hb => hw.2 (Or.inl hb), fun hb => hw.2 (Or.inr hb)⟩
  have havoid : ∀ x ∈ Q.support, x ∉ U := by
    intro x hx hxu
    rcases hQ x hx with hxuR | hxvR
    · have hempty := (hru.2.2.2.1).1
      have hm : x ∈ {a | a ∈ (gradingRoute G B C q hs L W P u).support} ∩ Z u :=
        ⟨hxuR, hZu hxu⟩
      rw [hempty] at hm
      exact hm
    · have hempty := (hrv.2.2.2.1).1
      have hm : x ∈ {a | a ∈ (gradingRoute G B C q hs L W P v).support} ∩ Z v :=
        ⟨hxvR, hZv hxu⟩
      rw [hempty] at hm
      exact hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hCq : x ∈ C ∪ {q}
    · rcases hCq with hxC | hxq
      · exact Or.inl (Or.inl ⟨hxC, havoid x hx⟩)
      · exact Or.inr hxq
    · rcases hQ x hx with hxu | hxv
      · obtain ⟨_, hxB, hnot, _⟩ := houtside u x hxu hCq
        exact Or.inl (Or.inr ⟨hxB, fun hb => hnot (hcover hb).1⟩)
      · obtain ⟨_, hxB, hnot, _⟩ := houtside v x hxv hCq
        exact Or.inl (Or.inr ⟨hxB, fun hb => hnot (hcover hb).2⟩)
  · intro b hb x hx hfar
    rcases hQ x hx with hxu | hxv
    · exact hru.2.2.1 b (hcover hb).1 x
        ⟨hxu, fun hxball => hfar (allowed_edge_ball_move he.1 2 hxball)⟩
    · exact hrv.2.2.1 b (hcover hb).2 x
        ⟨hxv, fun hxball => hfar (hxball.trans (by decide : (2 : ℕ∞) ≤ 3))⟩
  · intro x hx
    by_cases hCq : x ∈ C ∪ {q}
    · exact Or.inl hCq
    · rcases hQ x hx with hxu | hxv
      · obtain ⟨hux, hxB, _, hnot⟩ := houtside u x hxu hCq
        exact Or.inr ⟨⟨hxB, allowed_edge_ball_move he.1 1
          (le_of_eq (G.edist_eq_one_iff_adj.mpr hux))⟩, hnot⟩
      · obtain ⟨hvx, hxB, _, hnot⟩ := houtside v x hxv hCq
        exact Or.inr ⟨⟨hxB, (le_of_eq (G.edist_eq_one_iff_adj.mpr hvx)).trans
          (by decide : (1 : ℕ∞) ≤ 2)⟩, hnot⟩
  · intro c hc x hx hxv
    rcases hQ x hx with hxuR | hxvR
    · by_cases hxu : x = u.val
      · subst x
        exact fun hcu => huU c hc hcu.symm
      · exact hru.2.1 c (hZu hc) x ⟨hxuR, hxu⟩
    · exact hrv.2.1 c (hZv hc) x ⟨hxvR, hxv⟩

end TPerfect.Internal
