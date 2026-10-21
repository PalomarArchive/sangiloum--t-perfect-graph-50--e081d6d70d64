module

public import TPerfect.PositivePartialRopeV2
public import TPerfect.Potential
public import TPerfect.QuasiFiveArithmeticRopeV2
import TPerfect.Internal.ClosingSetup
import TPerfect.Internal.ClosingTwoCoveringPaths
import TPerfect.Internal.ClosingReturnPath
import TPerfect.Internal.ClosingNewPaths
import TPerfect.Internal.ClosingCycleConditions
import TPerfect.Internal.ClosingCycleAssembly

/-! Ordered closing construction with actual selected-prefix induction state. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- Close the actual selected traversal; the prefix certificate is internal induction state. -/
theorem closing_ordered_construction_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (q : Fin 5 → V)
    (Q : (i : Fin 4) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V)
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1
      ⟨4, by decide⟩ q Q B C)
    (heven2 : Even (Q 1 1).length)
    (heven4 : Even (Q 3 1).length)
    (hpotential : (3 : ℕ∞) ≤ potential G C (q (Fin.last 4)))
    (hprefix : ∀ choice : Fin 4 → Fin 2,
      let p : G.Walk (q 0) (q (Fin.last 4)) :=
        (Q 0 (choice 0)).append
          ((Q 1 (choice 1)).append
            ((Q 2 (choice 2)).append (Q 3 (choice 3))))
      p.IsPath ∧ p.toSubgraph.IsInduced) :
    ∃ R : Fin 2 → G.Walk (q (Fin.last 4)) (q 0),
      (∀ h : Fin 2, (R h).IsPath ∧ (R h).toSubgraph.IsInduced) ∧
      Odd (R 0).length ∧ Even (R 1).length ∧
      (let Qcycle : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1)) :=
         Fin.lastCases
           (fun h => (R h).copy rfl rfl)
           (fun i h => (Q i h).copy rfl (by
             congr 1
             fin_cases i <;> rfl))
       is_quasi_five_arithmetic_rope_v2 G X q Qcycle) := by
  have hsetting := hpartial.1
  obtain ⟨hs, L, W, P, u, v, he, hB, hCq, hfar⟩ :=
    closing_setup G X o s Cstar Bstar q1 q Q B C hpartial hpotential
  obtain ⟨b, a2, BB, S1, S2, hb, hBB, _, hS1, hiS1, hS2, hiS2,
      hpar, hsup1, hsup2, ha2, hab, hother, hanti⟩ :=
    closing_two_covering_paths G X o s Cstar Bstar q1 hsetting B C (q (Fin.last 4))
      hs hB hCq L W P u v he
  obtain ⟨a1, ret, ha1, ha1q, hret, hiret, hsupret⟩ :=
    closing_return_path G X o s Cstar Bstar q1 a2 hsetting ha2
  obtain ⟨R, hR, hodd, heven, hRX, hsep⟩ :=
    closing_new_paths G X o s Cstar Bstar q1 q Q B C hpartial u.val v.val hfar
      BB hBB b hb S1 S2 ⟨hS1, hiS1⟩ ⟨hS2, hiS2⟩ hpar hsup1 hsup2
      a2 ha2 hab hother hanti a1 ha1 ha1q ret ⟨hret, hiret⟩ hsupret
  refine ⟨R, hR, hodd, heven, ?_⟩
  have hweak := closing_cycle_conditions G X o s Cstar Bstar q1 q Q B C hpartial
    heven2 heven4 R hR hodd heven hRX
    (fun j i h => (hsep j i h).1) (fun j i h => (hsep j i h).2)

  classical
  let K : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1)) :=
    Fin.lastCases (fun h => (R h).copy rfl rfl)
      (fun i h => (Q i h).copy rfl (by congr 1; fin_cases i <;> rfl))
  change is_quasi_five_arithmetic_rope G X q K at hweak
  change is_quasi_five_arithmetic_rope_v2 G X q K
  obtain ⟨hpaths, hsupport, hoddpaths, hevenpaths, _, hdist⟩ := hweak
  refine ⟨hpaths, hsupport, hoddpaths, hevenpaths, ?_, hdist⟩
  intro choice
  let old : G.Walk (q 0) (q (Fin.last 4)) :=
    (Q 0 (choice 0)).append
      ((Q 1 (choice 1)).append
        ((Q 2 (choice 2)).append (Q 3 (choice 3))))
  have hp := hprefix (fun i => choice i.castSucc)
  change old.IsPath ∧ old.toSubgraph.IsInduced at hp
  have hmem : ∀ x ∈ old.support, ∃ i : Fin 4, x ∈ (Q i (choice i.castSucc)).support := by
    intro x hx
    have hv := old.mem_verts_toSubgraph.mpr hx
    simp only [old, Walk.toSubgraph_append, Subgraph.verts_sup, Set.mem_union] at hv
    rcases hv with hx | hx | hx | hx
    · exact ⟨0, (Q 0 _).mem_verts_toSubgraph.mp hx⟩
    · exact ⟨1, (Q 1 _).mem_verts_toSubgraph.mp hx⟩
    · exact ⟨2, (Q 2 _).mem_verts_toSubgraph.mp hx⟩
    · exact ⟨3, (Q 3 _).mem_verts_toSubgraph.mp hx⟩
  have hfar : (6 : ℕ∞) ≤ G.edist (q 0) (q (Fin.last 4)) := hdist 0 (Fin.last 4) (by decide)
  have hne : q 0 ≠ q (Fin.last 4) := by
    intro heq
    rw [heq, G.edist_self] at hfar
    norm_num at hfar
  have hnon : ¬ G.Adj (q 0) (q (Fin.last 4)) := by
    intro ha
    rw [G.edist_eq_one_iff_adj.mpr ha] at hfar
    norm_num at hfar
  have hinter : ∀ x ∈ old.support, x ∈ (R (choice 4)).support →
      x = q 0 ∨ x = q (Fin.last 4) := by
    intro x hx hr
    obtain ⟨i, hi⟩ := hmem x hx
    exact (hsep (choice 4) i (choice i.castSucc)).1 x hi hr
  have hnocross : ∀ x ∈ old.support, x ≠ q 0 → x ≠ q (Fin.last 4) →
      ∀ y ∈ (R (choice 4)).support, y ≠ q 0 → y ≠ q (Fin.last 4) → ¬ G.Adj x y := by
    intro x hx hx0 hxl y hy hy0 hyl
    obtain ⟨i, hi⟩ := hmem x hx
    exact (hsep (choice 4) i (choice i.castSucc)).2 x hi hx0 hxl y hy hy0 hyl
  have hcycle := closing_append_isCycle_and_isInduced old (R (choice 4))
    hp.1 (hR _).1 hp.2 (hR _).2 hne hnon hinter hnocross
  have hK4 : K 4 (choice 4) = R (choice 4) := by rfl
  have hK0 : K 0 (choice 0) = Q 0 (choice 0) := by rfl
  have hK1 : K 1 (choice 1) = Q 1 (choice 1) := by rfl
  have hK2 : K 2 (choice 2) = Q 2 (choice 2) := by rfl
  have hK3 : K 3 (choice 3) = Q 3 (choice 3) := by rfl
  simpa only [hK0, hK1, hK2, hK3, hK4, old, Walk.append_assoc] using hcycle

end TPerfect.Internal
end
