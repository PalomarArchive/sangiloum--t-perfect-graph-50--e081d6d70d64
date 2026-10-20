/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingAllowedEdge
public import TPerfect.GradingRoutes
import TPerfect.Internal.MixedPlainKeyedClassification
import TPerfect.Internal.GradingRouteFacts
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingBlockCore
import Lean.Elab.Tactic.Omega

/-! The mixed allowed-edge paths ending at the plain vertex, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

variable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hu : is_keyed G B C q hs u) (hv : is_plain G B C q hs v)
    (he : gradingAllowedEdge G B C q hs L W P u v)

include hu hv he

/-- A keyed-to-plain allowed edge gives two actual induced routes of opposite
parity, covering both near and far mixed cases. -/
theorem allowed_edge_mixed_target_plain_routes :
    let ru := keyDepth G B C q hs L u hu
    let t := internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩
    let Sa := gradingRoute G B C q hs L W P v
    let Sb := (gradingRoute G B C q hs L W P u).concat he.1
    Sa.IsPath ∧ Sa.toSubgraph.IsInduced ∧ Sb.IsPath ∧ Sb.toSubgraph.IsInduced ∧
      Sa.length = t ∧ Sb.length = ru + 3 ∧ Sa.length % 2 ≠ Sb.length % 2 ∧
      (∀ x ∈ Sa.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) ∧
      (∀ x ∈ Sb.support, x ∈ (gradingRoute G B C q hs L W P u).support ∨
        x ∈ (gradingRoute G B C q hs L W P v).support) := by
  classical
  dsimp only
  have hru := grading_routes G B C q hs L W P u
  have hrv := grading_routes G B C q hs L W P v
  obtain ⟨hgap, hpar, _⟩ := mixed_plain_keyed_classification
    G B C q hs L W P v u hv hu he.1.symm he.2.symm
  have hnoprefix : ∀ x ∈ ((keyedRoutePrefix G B C q hs L P u hu).map
      (Embedding.induce (C ∪ {q})).toHom).support, ¬ G.Adj x v.val := by
    intro x hx hxv
    obtain ⟨i, hi, _, hd⟩ := (hru.2.2.2 hu).1 x hx
    have hbound : internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤
        internalDepth G C q hs.2.2.2 ⟨v.val, Or.inl v.property.1⟩ - 2 := by omega
    exact (hrv.2.2.1 hv).2 (L.enumeration i).val hbound (hi.symm ▸ hxv).symm
  have hnovb : ¬ G.Adj v.val (keyWitness G B C q hs L W u hu) :=
    (exists_even_walk_le_two_and_not_adj_of_common_parent hs.1 he.1
      (W u hu).property.2.1.symm).2
  have hfresh : v.val ∉ (gradingRoute G B C q hs L W P u).support := by
    intro hx
    rw [gradingRoute] at hx
    simp only [dif_neg hu, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hxb) | hxu
    · obtain ⟨i, hi, _, hd⟩ := (hru.2.2.2 hu).1 v.val hx
      have hiv : (L.enumeration i).val =
          (⟨v.val, Or.inl v.property.1⟩ : ↥(C ∪ {q})) := Subtype.ext hi
      rw [hiv] at hd
      omega
    · exact Set.disjoint_left.mp hs.2.2.1.1 (hxb.symm ▸ (W u hu).property.1)
        v.property.1
    · exact he.1.ne hxu.symm
  have hno : ∀ x ∈ (gradingRoute G B C q hs L W P u).support,
      G.Adj x v.val → x = u.val := by
    intro x hx hxv
    rw [gradingRoute] at hx
    simp only [dif_neg hu, Walk.support_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hxb) | hxu
    · exact (hnoprefix x hx hxv).elim
    · change x = keyWitness G B C q hs L W u hu at hxb
      exact (hnovb (hxb ▸ hxv.symm)).elim
    · exact hxu
  obtain ⟨hpath, hind⟩ := isPath_and_isInduced_concat_of_no_chord
    (gradingRoute G B C q hs L W P u) hru.1 hru.2.1 hfresh he.1 hno
  have hla := grading_route_length_plain G B C q hs L W P v hv
  have hlb : ((gradingRoute G B C q hs L W P u).concat he.1).length =
      keyDepth G B C q hs L u hu + 3 := by
    rw [Walk.length_concat, grading_route_length_keyed G B C q hs L W P u hu]
  refine ⟨hrv.1, hrv.2.1, hpath, hind, hla, hlb, ?_, ?_, ?_⟩
  · rw [hla, hlb]
    omega
  · exact fun _ hx => Or.inr hx
  · intro x hx
    simp only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr (Walk.end_mem_support _)

end TPerfect.Internal
