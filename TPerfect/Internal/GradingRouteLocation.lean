/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingRoutes
public import TPerfect.GradingLater
public import TPerfect.GradingRetainedCover
public import TPerfect.ClosedBall
import TPerfect.Internal.GradingFarLevels
import TPerfect.Internal.GradingRoutePlain
import TPerfect.Internal.GradingRouteKeyed
import Lean.Elab.Tactic.Omega

/-! The location of the fixed route, the source manuscript. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal

/-- Clause (d) of Route to a vertex, retaining the same fixed route and witness. -/
theorem grading_route_location {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    let R := gradingRoute G B C q hs L W P z
    let Z : Set V := {w | ∃ wF : {w : V // w ∈ C ∧ 5 < G.edist q w},
      wF.val = w ∧ grading_earlier G B C q hs L z wF}
    let Bz := gradingRetainedCover G B C q hs L z
    (({v : V | v ∈ R.support} ∩ Z = ∅) ∧
      (is_plain G B C q hs z →
        {v : V | v ∈ R.support} \ (C ∪ {q}) = ∅) ∧
      ((hk : is_keyed G B C q hs z) →
        let b := keyWitness G B C q hs L W z hk
        ({v : V | v ∈ R.support} \ (C ∪ {q}) = {b}) ∧
          b ∈ (G.neighborSet z.val ∩ B) \ (Bz ∪ closedBall G q 4))) := by
  classical
  dsimp only
  have hne (w : {w : V // w ∈ C ∧ 5 < G.edist q w})
      (hw : grading_earlier G B C q hs L z w) : w.val ≠ z.val := by
    intro he
    have he' : w = z := Subtype.ext he
    subst w
    simp only [grading_earlier, Prod.lex_def, lt_self_iff_false, false_or,
      and_false] at hw
  by_cases hp : is_plain G B C q hs z
  · have ht := grading_far_internal_depth_ge_six G C q hs.2.2.2
      ⟨z.val, z.property.1, not_le.mpr z.property.2⟩
    refine ⟨?_, ?_, fun hk => False.elim (hk hp)⟩
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, w, rfl, hw⟩
      obtain ⟨i, hi, _, hdepth⟩ :=
        ((grading_routes G B C q hs L W P z).2.2.1 hp).1 w.val hx (hne w hw)
      have he : (L.enumeration i).val =
          (⟨w.val, Or.inl w.property.1⟩ : ↥(C ∪ {q})) := Subtype.ext hi
      rw [he] at hdepth
      have hlater := ((grading_later_vertices G B C q hs L z).1 hp w hw).1
      have htpos : 0 < internalDepth G C q hs.2.2.2
          ⟨z.val, Or.inl z.property.1⟩ := lt_of_lt_of_le (by decide : 0 < 6) ht
      exact (not_lt_of_ge hlater)
        (lt_of_le_of_lt hdepth (Nat.sub_lt htpos (by decide)))
    · intro _
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, houtside⟩
      have hx := (grading_route_plain_support_iff G B C q hs L W P z hp x).mp hx
      rcases hx with hx | rfl
      · rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
        obtain ⟨v, _, rfl⟩ := hx
        exact houtside v.property
      · exact houtside (Or.inl z.property.1)
  · have hk : is_keyed G B C q hs z := hp
    have hbB : keyWitness G B C q hs L W z hk ∈ B := (W z hk).property.1
    have hbC : keyWitness G B C q hs L W z hk ∉ C :=
      Set.disjoint_left.mp hs.2.2.1.1 hbB
    have hdist : 5 ≤ G.dist q (keyWitness G B C q hs L W z hk) :=
      ((grading_routes G B C q hs L W P z).2.2.2 hk).2.2.2.1
    have hreach : G.Reachable q (keyWitness G B C q hs L W z hk) :=
      ⟨((keyedRoutePrefix G B C q hs L P z hk).map
        (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).concat
          (W z hk).property.2.2⟩
    have hbball : keyWitness G B C q hs L W z hk ∉ closedBall G q 4 := by
      intro hb
      change G.edist q (keyWitness G B C q hs L W z hk) ≤ (4 : ℕ∞) at hb
      rw [← hreach.coe_dist_eq_edist] at hb
      have hd : G.dist q (keyWitness G B C q hs L W z hk) ≤ 4 := by
        exact_mod_cast hb
      omega
    have hbq : keyWitness G B C q hs L W z hk ≠ q := by
      intro he
      apply hbball
      rw [he]
      simp only [closedBall, Set.mem_ofPred_eq, SimpleGraph.edist_self, zero_le]
    have hbU : keyWitness G B C q hs L W z hk ∉ C ∪ {q} := by
      rintro (hb | hb)
      · exact hbC hb
      · exact hbq hb
    have hsupport (x : V) : x ∈ (gradingRoute G B C q hs L W P z).support ↔
        x ∈ ((keyedRoutePrefix G B C q hs L P z hk).map
          (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).support ∨
        x = keyWitness G B C q hs L W z hk ∨ x = z.val := by
      simpa only [or_assoc] using
        (grading_route_keyed_support_iff G B C q hs L W P z hk x)
    refine ⟨?_, fun hp' => False.elim (hk hp'), ?_⟩
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, w, rfl, hw⟩
      rcases (hsupport w.val).mp hx with hx | hb | hz
      · obtain ⟨i, hi, _, hdepth⟩ :=
          ((grading_routes G B C q hs L W P z).2.2.2 hk).1 w.val hx
        have he : (L.enumeration i).val =
            (⟨w.val, Or.inl w.property.1⟩ : ↥(C ∪ {q})) := Subtype.ext hi
        rw [he] at hdepth
        have hlater := ((grading_later_vertices G B C q hs L z).2 hk w hw).1
        omega
      · exact hbC (hb ▸ w.property.1)
      · exact hne w hw hz
    · intro hk'
      have heq : hk' = hk := Subsingleton.elim _ _
      subst hk'
      refine ⟨?_, ⟨(W z hk).property.2.1.symm, hbB⟩, ?_⟩
      · ext x
        constructor
        · rintro ⟨hx, houtside⟩
          rcases (hsupport x).mp hx with hx | hb | rfl
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
            obtain ⟨v, _, rfl⟩ := hx
            exact False.elim (houtside v.property)
          · exact hb
          · exact False.elim (houtside (Or.inl z.property.1))
        · intro hx
          have he : x = keyWitness G B C q hs L W z hk := hx
          subst x
          exact ⟨(hsupport _).mpr (Or.inr (Or.inl rfl)), hbU⟩
      · rintro (hbret | hbball')
        · simp only [gradingRetainedCover, dite_eq_right hk, Set.mem_ofPred_eq] at hbret
          exact hbret.2 (keyIndex G B C q hs L z hk) le_rfl
            (W z hk).property.2.2.symm
        · exact hbball hbball'

end TPerfect.Internal
end
