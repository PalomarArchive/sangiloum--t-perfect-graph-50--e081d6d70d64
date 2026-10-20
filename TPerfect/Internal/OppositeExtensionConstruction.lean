/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.Extension
public import TPerfect.Potential
import TPerfect.AllowedEdgeExtension
import TPerfect.Internal.GradingListingFacts
import TPerfect.Internal.GradingKeyWitnessFamilyExistence
import TPerfect.Internal.GradingRoutePrefixChoices
import TPerfect.Internal.OppositeEarliestActive
import TPerfect.Internal.OppositeSeparator
import TPerfect.Internal.OppositePotentialTransport

/-! Full ordinary construction for the source manuscript.
All grading choices and intermediate geometric data are produced internally. -/

public section
namespace TPerfect.Internal

/-- An opposite-parity extension with the source cost-three potential budget. -/
theorem opposite_extension_construction {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : ℤ) (hc : 2 ≤ c)
    (B C : Set V) (q : V)
    (hsetting : is_extension_setting G B C q)
    (hpotential : ((c + 3).toNat : ℕ∞) ≤ potential G C q) :
    ∃ (B' C' : Set V) (q' : V) (paths : Finset (G.Walk q q')),
      is_extension G B C q B' C' q' paths ∧
      paths.card = 2 ∧
      (∃ Q₁ ∈ paths, Odd Q₁.length) ∧
      (∃ Q₂ ∈ paths, Even Q₂.length) ∧
      (c.toNat : ℕ∞) ≤ potential G C' q' := by
  classical
  obtain ⟨L⟩ := nonempty_grading_listing G C q hsetting.2.2.2
  obtain ⟨W⟩ := nonempty_grading_key_witnesses G B C q hsetting L
  obtain ⟨P⟩ := nonempty_grading_route_prefixes G B C q hsetting L
  obtain ⟨w, X, D, hwactive, _, hXconn, _, hneighbor, hXlater,
      hDX, hDfar, hDconn, hDchi⟩ :=
    opposite_joint_far_component G c hc B C q hsetting L W P hpotential
  obtain ⟨wF, hwF, u, huw, huearlier, hparity⟩ := hwactive
  have hwFeq : wF = w := Subtype.ext hwF
  subst wF
  obtain ⟨K, _, _, _, z, _, _, _, _, U, hDU, hUX, hUconn, hcase⟩ :=
    opposite_separator G X D u.val w.val hsetting.1 huw hXconn hneighbor hDX hDconn hDfar
  have hUfar : ∀ x ∈ U, x ∈ C ∧ 5 < G.edist q x := by
    intro x hx
    obtain ⟨xF, heq, _⟩ := hXlater x (hUX hx)
    exact heq ▸ xF.property
  have hUlater : ∀ (x : V) (hx : x ∈ U),
      grading_earlier G B C q hsetting L u ⟨x, hUfar x hx⟩ ∧
      grading_earlier G B C q hsetting L w ⟨x, hUfar x hx⟩ := by
    intro x hx
    obtain ⟨xF, heq, hwx⟩ := hXlater x (hUX hx)
    have hxFeq : xF = ⟨x, hUfar x hx⟩ := Subtype.ext heq
    rw [hxFeq] at hwx
    exact ⟨Prod.Lex.trans huearlier hwx, hwx⟩
  have hUne : U.Nonempty := by
    obtain ⟨x⟩ := hUconn.nonempty
    exact ⟨x.val, x.property⟩
  rcases hcase with ⟨_, huU, hwU⟩ | ⟨_, hwU, huU⟩
  · have hallowed : gradingAllowedEdge G B C q hsetting L W P w u :=
      ⟨huw.symm, hparity.symm⟩
    have hUlater' : ∀ (x : V) (hx : x ∈ U),
        grading_earlier G B C q hsetting L w ⟨x, hUfar x hx⟩ ∧
        grading_earlier G B C q hsetting L u ⟨x, hUfar x hx⟩ :=
      fun x hx => (hUlater x hx).symm
    obtain ⟨B', paths, hext, hcard, hodd, heven⟩ :=
      TPerfect.allowed_edge_extension G B C q hsetting L W P w u hallowed U
        hUfar hUne hUconn hUlater' huU hwU
    exact ⟨B', U, u.val, paths, hext, hcard, hodd, heven,
      opposite_potential_transport G c D U w.val u.val hDU hDfar hDchi (Or.inr huw.symm)⟩
  · have hallowed : gradingAllowedEdge G B C q hsetting L W P u w :=
      ⟨huw, hparity⟩
    obtain ⟨B', paths, hext, hcard, hodd, heven⟩ :=
      TPerfect.allowed_edge_extension G B C q hsetting L W P u w hallowed U
        hUfar hUne hUconn hUlater hwU huU
    exact ⟨B', U, w.val, paths, hext, hcard, hodd, heven,
      opposite_potential_transport G c D U w.val w.val hDU hDfar hDchi (Or.inl rfl)⟩

end TPerfect.Internal
end
