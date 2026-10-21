/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.PositivePartialRopeV2
public import TPerfect.Potential
import TPerfect.Internal.RopeFirstExtensionV2
import TPerfect.Internal.RopeExtensionStepsWithWitnesses
import TPerfect.Internal.RopeOrderedAppend
import TPerfect.Internal.PositiveChainV2Assembly
import TPerfect.Internal.RopeInitialPotential

/-! The four dependent extensions of the source manuscript. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal

private theorem four_iSup {α : Type*} [CompleteLattice α] (f : Fin 4 → α) :
    (⨆ i, f i) = f 0 ⊔ f 1 ⊔ f 2 ⊔ f 3 := by
  apply le_antisymm
  · apply iSup_le
    intro i
    fin_cases i
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  · apply sup_le
    · apply sup_le
      · apply sup_le
        · exact le_iSup f 0
        · exact le_iSup f 1
      · exact le_iSup f 2
    · exact le_iSup f 3

/-- Construct the four-segment positive partial rope with the prescribed
stage equalities, even alternatives, and final potential at least three. -/
theorem rope_four_stages_ordered_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (hrope : is_rope_setting G X o s Cstar Bstar q1)
    (hpotential : (11 : ℕ∞) ≤ potential G Cstar q1) :
    ∃ (q : Fin 5 → V)
      (Q : (i : Fin 4) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
      (B C : Set V),
      is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ⟨4, by decide⟩ q Q B C ∧
      Q 0 1 = Q 0 0 ∧ Q 2 1 = Q 2 0 ∧
      Even (Q 1 1).length ∧ Even (Q 3 1).length ∧
      (3 : ℕ∞) ≤ potential G C (q (Fin.last 4)) ∧
      (∀ choice : Fin 4 → Fin 2,
        let P := (Q 0 (choice 0)).append
          ((Q 1 (choice 1)).append ((Q 2 (choice 2)).append (Q 3 (choice 3))))
        P.IsPath ∧ P.toSubgraph.IsInduced ∧
          P.toSubgraph = ⨆ i : Fin 4, (Q i (choice i)).toSubgraph) := by
  classical
  obtain ⟨B1, C1, q2, R1, hpartial1, hpot1⟩ :=
    rope_first_extension_v2 G X o s Cstar Bstar q1 hrope hpotential
  let a1 : Fin 2 → V := ![q1, q2]
  let P1 : (i : Fin 1) → Fin 2 → G.Walk (a1 i.castSucc) (a1 i.succ) :=
    fun i _ => R1.copy (by fin_cases i; rfl) (by fin_cases i; rfl)
  have hpot1' : (10 : ℕ∞) ≤ potential G C1 (a1 (Fin.last 1)) := hpot1
  obtain ⟨B2, C2, q3, R2, _, heven2, hpartial2, hpot2, hext2⟩ :=
    rope_opposite_step_with_extension G X o s Cstar Bstar q1 ⟨1, by decide⟩ (by decide)
      a1 P1 B1 C1 7 (by norm_num) hpartial1 hpot1'
  let a2 : Fin 3 → V := Fin.lastCases q3 a1
  let P2 : (i : Fin 2) → Fin 2 → G.Walk (a2 i.castSucc) (a2 i.succ) :=
    Fin.lastCases
      (fun h => (R2 h).copy
        (by change a1 (Fin.last 1) = Fin.lastCases q3 a1 (Fin.last 1).castSucc
            simp only [Fin.lastCases_castSucc])
        (by change q3 = Fin.lastCases q3 a1 (Fin.last 2)
            simp only [Fin.lastCases_last]))
      (fun i h => (P1 i h).copy (by simp [a2])
        (by simp [a2, ← Fin.castSucc_succ]))
  have hpot2' : (7 : ℕ∞) ≤ potential G C2 (a2 (Fin.last 2)) := by
    have ha2 : a2 (Fin.last 2) = q3 := Fin.lastCases_last
    rw [ha2]
    simpa using hpot2
  obtain ⟨B3, C3, q4, R3, _, hpartial3, hpot3, hext3⟩ :=
    rope_prescribed_step_with_extension G X o s Cstar Bstar q1 ⟨2, by decide⟩ (by decide)
      a2 P2 B2 C2 6 (by norm_num) hpartial2 hpot2'
  let a3 : Fin 4 → V := Fin.lastCases q4 a2
  let P3 : (i : Fin 3) → Fin 2 → G.Walk (a3 i.castSucc) (a3 i.succ) :=
    Fin.lastCases
      (fun _ => (R3).copy
        (by change a2 (Fin.last 2) = Fin.lastCases q4 a2 (Fin.last 2).castSucc
            simp only [Fin.lastCases_castSucc])
        (by change q4 = Fin.lastCases q4 a2 (Fin.last 3)
            simp only [Fin.lastCases_last]))
      (fun i h => (P2 i h).copy (by simp [a3])
        (by simp [a3, ← Fin.castSucc_succ]))
  have hpot3' : (6 : ℕ∞) ≤ potential G C3 (a3 (Fin.last 3)) := by
    have ha3 : a3 (Fin.last 3) = q4 := Fin.lastCases_last
    rw [ha3]
    simpa using hpot3
  obtain ⟨B4, C4, q5, R4, _, heven4, hpartial4, hpot4, hext4⟩ :=
    rope_opposite_step_with_extension G X o s Cstar Bstar q1 ⟨3, by decide⟩ (by decide)
      a3 P3 B3 C3 3 (by norm_num) hpartial3 hpot3'
  let a4 : Fin 5 → V := Fin.lastCases q5 a3
  let P4 : (i : Fin 4) → Fin 2 → G.Walk (a4 i.castSucc) (a4 i.succ) :=
    Fin.lastCases
      (fun h => (R4 h).copy
        (by change a3 (Fin.last 3) = Fin.lastCases q5 a3 (Fin.last 3).castSucc
            simp only [Fin.lastCases_castSucc])
        (by change q5 = Fin.lastCases q5 a3 (Fin.last 4)
            simp only [Fin.lastCases_last]))
      (fun i h => (P3 i h).copy (by simp [a4])
        (by simp [a4, ← Fin.castSucc_succ]))
  refine ⟨a4, P4, B4, C4, hpartial4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change P4 (((0 : Fin 1).castSucc).castSucc).castSucc 1 =
      P4 (((0 : Fin 1).castSucc).castSucc).castSucc 0
    simp only [P4, P3, P2, P1, Fin.lastCases_castSucc]
  · change P4 (Fin.last 2).castSucc 1 = P4 (Fin.last 2).castSucc 0
    simp only [P4, P3, Fin.lastCases_castSucc, Fin.lastCases_last]
  · change Even (P4 ((Fin.last 1).castSucc).castSucc 1).length
    simpa only [P4, P3, P2, Fin.lastCases_castSucc, Fin.lastCases_last,
      SimpleGraph.Walk.length_copy] using heven2
  · change Even (P4 (Fin.last 3) 1).length
    simpa only [P4, Fin.lastCases_last, SimpleGraph.Walk.length_copy] using heven4
  · have ha4 : a4 (Fin.last 4) = q5 := Fin.lastCases_last
    rw [ha4]
    simpa using hpot4

  · intro choice
    have hR1 := hpartial1.2.2.2.2.2.1 0 0
    have hfirst : R1.IsPath ∧ R1.toSubgraph.IsInduced := by
      simpa only [P1, SimpleGraph.Walk.isPath_copy, chain_v2_copy_toSubgraph] using hR1
    have hU1 : R1.toSubgraph = ⨆ i : Fin 1, (P1 i 0).toSubgraph := by
      simp only [P1, chain_v2_copy_toSubgraph, iSup_const]
    have h2 := positive_chain_selected_append G X o s Cstar Bstar q1 (⟨1, of_decide_eq_true rfl⟩ : {n : ℕ // 1 ≤ n ∧ n ≤ 4})
      a1 P1 B1 C1 B2 C2 q3 {R2 0, R2 1} hpartial1 hext2 (fun _ => 0)
      R1 hfirst.1 hfirst.2 hU1 (R2 (choice 1)) (by generalize choice 1 = h; fin_cases h <;> simp)
    have hU2 : (R1.append (R2 (choice 1))).toSubgraph =
        ⨆ i : Fin 2, (P2 i (choice i.castSucc.castSucc)).toSubgraph := by
      simp [chain_v2_fin_iSup_split, P2, P1, SimpleGraph.Walk.toSubgraph_append]
      rfl
    have h3 := positive_chain_selected_append G X o s Cstar Bstar q1 (⟨2, of_decide_eq_true rfl⟩ : {n : ℕ // 1 ≤ n ∧ n ≤ 4})
      a2 P2 B2 C2 B3 C3 q4 {R3, R3} hpartial2 hext3
      (fun i => choice i.castSucc.castSucc) (R1.append (R2 (choice 1)))
      h2.1 h2.2 hU2 R3 (by simp)
    have hU3 : ((R1.append (R2 (choice 1))).append R3).toSubgraph =
        ⨆ i : Fin 3, (P3 i (choice i.castSucc)).toSubgraph := by
      simp [chain_v2_fin_iSup_split, P3, P2, P1, SimpleGraph.Walk.toSubgraph_append]
      rfl
    have h4 := positive_chain_selected_append G X o s Cstar Bstar q1 (⟨3, of_decide_eq_true rfl⟩ : {n : ℕ // 1 ≤ n ∧ n ≤ 4})
      a3 P3 B3 C3 B4 C4 q5 {R4 0, R4 1} hpartial3 hext4
      (fun i => choice i.castSucc) ((R1.append (R2 (choice 1))).append R3)
      h3.1 h3.2 hU3 (R4 (choice 3)) (by generalize choice 3 = h; fin_cases h <;> simp)
    have hU4 : (((R1.append (R2 (choice 1))).append R3).append (R4 (choice 3))).toSubgraph =
        ⨆ i : Fin 4, (P4 i (choice i)).toSubgraph := by
      simp [chain_v2_fin_iSup_split, P4, P3, P2, P1, SimpleGraph.Walk.toSubgraph_append]
      rfl
    change (R1.append ((R2 (choice 1)).append (R3.append (R4 (choice 3))))).IsPath ∧
      (R1.append ((R2 (choice 1)).append (R3.append (R4 (choice 3))))).toSubgraph.IsInduced ∧ _
    have hwalk : R1.append ((R2 (choice 1)).append (R3.append (R4 (choice 3)))) =
        ((R1.append (R2 (choice 1))).append R3).append (R4 (choice 3)) := by
      calc
        R1.append ((R2 (choice 1)).append (R3.append (R4 (choice 3)))) =
            (R1.append (R2 (choice 1))).append (R3.append (R4 (choice 3))) :=
          SimpleGraph.Walk.append_assoc _ _ _
        _ = ((R1.append (R2 (choice 1))).append R3).append (R4 (choice 3)) :=
          SimpleGraph.Walk.append_assoc _ _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hwalk]
      exact h4.1
    · rw [hwalk]
      exact h4.2
    · simp only [SimpleGraph.Walk.toSubgraph_append, four_iSup, sup_assoc]

/-- A set requiring twenty-three colours supplies the coherent four-segment
partial rope and all parity and potential data required by Closing. -/
theorem rope_four_stages_ordered_from_chromatic_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V)
    (ho : OddGirthAtLeast G 15)
    (hχ : 23 ≤ (G.induce X).chromaticNumber.toNat) :
    ∃ Y : Set V, Y ⊆ X ∧
      ∃ (o : Y) (s : ℕ) (Cstar Bstar : Set V) (q1 : V)
        (q : Fin 5 → V)
        (Q : (i : Fin 4) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
        (B C : Set V),
        is_positive_partial_rope_v2 G Y o s Cstar Bstar q1 ⟨4, by decide⟩ q Q B C ∧
        Q 0 1 = Q 0 0 ∧ Q 2 1 = Q 2 0 ∧
        Even (Q 1 1).length ∧ Even (Q 3 1).length ∧
        (3 : ℕ∞) ≤ potential G C (q (Fin.last 4)) ∧
        (∀ choice : Fin 4 → Fin 2,
          let P := (Q 0 (choice 0)).append
            ((Q 1 (choice 1)).append ((Q 2 (choice 2)).append (Q 3 (choice 3))))
          P.IsPath ∧ P.toSubgraph.IsInduced ∧
            P.toSubgraph = ⨆ i : Fin 4, (Q i (choice i)).toSubgraph) := by
  obtain ⟨Y, hYX, _, _, o, s, Cstar, Bstar, q1, _, hrope, _, _, _, _, hpot⟩ :=
    rope_initial_potential G X ho hχ
  obtain ⟨q, Q, B, C, hpartial, hdup1, hdup3, heven2, heven4, hpot4, hordered⟩ :=
    rope_four_stages_ordered_v2 G Y o s Cstar Bstar q1 hrope hpot
  exact ⟨Y, hYX, o, s, Cstar, Bstar, q1, q, Q, B, C,
    hpartial, hdup1, hdup3, heven2, heven4, hpot4, hordered⟩

end TPerfect.Internal
end
