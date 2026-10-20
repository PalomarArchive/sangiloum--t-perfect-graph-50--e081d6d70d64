module

public import TPerfect.PositivePartialRopeV2
public import TPerfect.GradingAllowedEdge
public import TPerfect.Potential
import TPerfect.Internal.ClosingAllowedEdge
import TPerfect.Internal.GradingListingFacts
import TPerfect.Internal.GradingKeyWitnessFamilyExistence
import TPerfect.Internal.GradingRoutePrefixChoices

/-! The actual extension setting, grading choices and allowed edge for Closing. -/

public section
namespace TPerfect.Internal

/-- A four-segment partial rope of potential at least three supplies the complete
Closing setup, including ambient farness from every existing anchor. -/
theorem closing_setup {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (q : Fin 5 → V)
    (Q : (i : Fin 4) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V)
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1
      ⟨4, by decide⟩ q Q B C)
    (hpotential : (3 : ℕ∞) ≤ potential G C (q (Fin.last 4))) :
    ∃ hs : is_extension_setting G B C (q (Fin.last 4)),
      ∃ (L : GradingListing G C (q (Fin.last 4)) hs.2.2.2)
        (W : GradingKeyWitnesses G B C (q (Fin.last 4)) hs L)
        (P : GradingRoutePrefixes G B C (q (Fin.last 4)) hs L)
        (u v : {z : V // z ∈ C ∧ 5 < G.edist (q (Fin.last 4)) z}),
        gradingAllowedEdge G B C (q (Fin.last 4)) hs L W P u v ∧
        B ⊆ Bstar ∧ C ∪ {q (Fin.last 4)} ⊆ Cstar ∧
        ∀ i : Fin 5, (6 : ℕ∞) ≤ G.edist (q i) u.val ∧
          (6 : ℕ∞) ≤ G.edist (q i) v.val := by
  classical
  obtain ⟨hrope, _, hB, hC, hanchors, _, _, _, hP1, hP2, _⟩ := hpartial
  have hlast : q (Fin.last 4) ∈ Cstar \ C := by
    simpa only [Fin.succ_last] using hanchors (Fin.last 3)
  have hs : is_extension_setting G B C (q (Fin.last 4)) :=
    ⟨hrope.1, hlast.2, hP1.1, hP1.2⟩
  obtain ⟨L⟩ := nonempty_grading_listing G C (q (Fin.last 4)) hs.2.2.2
  obtain ⟨W⟩ := nonempty_grading_key_witnesses G B C (q (Fin.last 4)) hs L
  obtain ⟨P⟩ := nonempty_grading_route_prefixes G B C (q (Fin.last 4)) hs L
  obtain ⟨u, v, he⟩ := closing_allowed_edge G B C (q (Fin.last 4)) hs L W P hpotential
  refine ⟨hs, L, W, P, u, v, he, hB, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact hC hx
    · exact hx ▸ hlast.1
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · constructor
      · exact (ENat.add_one_le_iff (by norm_num : (5 : ℕ∞) ≠ ⊤)).mpr u.property.2
      · exact (ENat.add_one_le_iff (by norm_num : (5 : ℕ∞) ≠ ⊤)).mpr v.property.2
    · exact ⟨hP2.2 j u.val (Or.inl u.property.1),
        hP2.2 j v.val (Or.inl v.property.1)⟩

end TPerfect.Internal
end
