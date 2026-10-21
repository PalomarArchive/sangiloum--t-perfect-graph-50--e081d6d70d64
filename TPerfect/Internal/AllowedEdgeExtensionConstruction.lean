/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingEarlier
public import TPerfect.Extension
import TPerfect.Internal.AllowedEdgeExtensionBase
import TPerfect.Internal.AllowedEdgeRoutePair
import TPerfect.Internal.AllowedEdgeExtensionPath
import Lean.Elab.Tactic.Omega

/-! The complete ordinary Allowed edge construction, the source manuscript.
This theorem preserves the stated interface. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The exact Allowed edge extension, assembled from the actual route cases
and the common retained-cover separation proofs. -/
theorem allowed_edge_extension_construction {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hallowed : gradingAllowedEdge G B C q hs L W P u v)
    (U : Set V)
    (hUfar : ∀ z ∈ U, z ∈ C ∧ 5 < G.edist q z)
    (_hUne : U.Nonempty)
    (hUconn : (G.induce U).Connected)
    (hUlater : ∀ (z : V) (hz : z ∈ U),
      grading_earlier G B C q hs L u ⟨z, hUfar z hz⟩ ∧
      grading_earlier G B C q hs L v ⟨z, hUfar z hz⟩)
    (hvU : ∃ z ∈ U, G.Adj v.val z)
    (huU : ∀ z ∈ U, ¬ G.Adj u.val z) :
    ∃ (B' : Set V) (paths : Finset (G.Walk q v.val)),
      is_extension G B C q B' U v.val paths ∧
      paths.card = 2 ∧
      (∃ Q₁ ∈ paths, Odd Q₁.length) ∧
      (∃ Q₂ ∈ paths, Even Q₂.length) := by
  classical
  obtain ⟨w₀, _, hB, hcommon, hUC, hvCU, hconn, hcover, hfar, hq⟩ :=
    allowed_edge_extension_base G B C q hs L W P u v hallowed U hUfar hUconn hUlater hvU
  let B' := gradingRetainedCover G B C q hs L w₀
  let Sa := gradingRoute G B C q hs L W P v
  obtain ⟨Sb, hsa, hisa, hsb, hisb, hpar, hsuba, hsubb⟩ :=
    allowed_edge_route_pair G B C q hs L W P u v hallowed U hUfar hUlater hvU
  have hpa := allowed_edge_extension_path G B C q hs L W P u v hallowed
    U hUfar hUlater huU w₀ hcommon Sa hsuba
  have hpb := allowed_edge_extension_path G B C q hs L W P u v hallowed
    U hUfar hUlater huU w₀ hcommon Sb hsubb
  have hne : Sa ≠ Sb := by
    intro heq
    exact hpar (congrArg (fun Q : G.Walk q v.val => Q.length % 2) heq)
  let paths : Finset (G.Walk q v.val) := {Sa, Sb}
  have hcard : paths.card = 2 := Finset.card_pair hne
  have hext : is_extension G B C q B' U v.val paths := by
    refine ⟨hs, hB, hUC, hvCU, Or.inr hcard, hconn, hcover, hfar, hq, ?_⟩
    intro Q hQ
    change Q ∈ ({Sa, Sb} : Finset (G.Walk q v.val)) at hQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact ⟨hsa, hisa, hpa⟩
    · exact ⟨hsb, hisb, hpb⟩
  have hmemA : Sa ∈ paths := Finset.mem_insert_self Sa {Sb}
  have hmemB : Sb ∈ paths := Finset.mem_insert_of_mem (Finset.mem_singleton_self Sb)
  refine ⟨B', paths, hext, hcard, ?_⟩
  by_cases ha : Sa.length % 2 = 1
  · have hb : Sb.length % 2 = 0 := by
      change Sa.length % 2 ≠ Sb.length % 2 at hpar
      omega
    exact ⟨⟨Sa, hmemA, Nat.odd_iff.mpr ha⟩, ⟨Sb, hmemB, Nat.even_iff.mpr hb⟩⟩
  · have ha0 : Sa.length % 2 = 0 := by omega
    have hb : Sb.length % 2 = 1 := by
      change Sa.length % 2 ≠ Sb.length % 2 at hpar
      omega
    exact ⟨⟨Sb, hmemB, Nat.odd_iff.mpr hb⟩, ⟨Sa, hmemA, Nat.even_iff.mpr ha0⟩⟩

end TPerfect.Internal
