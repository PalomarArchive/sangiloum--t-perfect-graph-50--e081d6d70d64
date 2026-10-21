module

public import TPerfect.PositivePartialRopeV2
public import TPerfect.QuasiFiveArithmeticRope
import TPerfect.Internal.ClosingCycleAssembly

/-! Closing Step 6, the source manuscript. -/

set_option backward.isDefEq.respectTransparency.types false
public section
namespace TPerfect.Internal
open SimpleGraph

/-- The actual closing paths and their proved separation complete all rope clauses. -/
theorem closing_cycle_conditions {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V) (q : Fin 5 → V)
    (Q : (i : Fin 4) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V)
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1
      ⟨4, by decide⟩ q Q B C)
    (heven2 : Even (Q 1 1).length) (heven4 : Even (Q 3 1).length)
    (R : Fin 2 → G.Walk (q (Fin.last 4)) (q 0))
    (hR : ∀ h, (R h).IsPath ∧ (R h).toSubgraph.IsInduced)
    (hodd : Odd (R 0).length) (heven : Even (R 1).length)
    (hRX : ∀ h, ∀ x ∈ (R h).support, x ∈ X)
    (hmeet : ∀ j i h, ∀ x ∈ (Q i h).support, x ∈ (R j).support → x = q 0 ∨ x = q (Fin.last 4))
    (hcross : ∀ j i h, ∀ x ∈ (Q i h).support, x ≠ q 0 → x ≠ q (Fin.last 4) →
      ∀ y ∈ (R j).support, y ≠ q 0 → y ≠ q (Fin.last 4) → ¬ G.Adj x y) :
    let Qcycle : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1)) :=
      Fin.lastCases
        (fun h => (R h).copy rfl rfl)
        (fun i h => (Q i h).copy rfl (by congr 1; fin_cases i <;> rfl))
    is_quasi_five_arithmetic_rope G X q Qcycle := by
  classical
  obtain ⟨hsetting, hfirst, _, _, _, hQ, hpar, hselect, _, _, hdist, _, hQsupport, _⟩ := hpartial
  let K : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1)) :=
    Fin.lastCases (fun h => (R h).copy rfl rfl)
      (fun i h => (Q i h).copy rfl (by congr 1; fin_cases i <;> rfl))
  change is_quasi_five_arithmetic_rope G X q K
  have hCX : Cstar ⊆ X := by
    obtain ⟨D, hD⟩ := hsetting.2.2.2.1
    intro x hx
    rw [← hD] at hx
    obtain ⟨z, _, rfl⟩ := hx
    obtain ⟨zX, _, hz⟩ := z.property
    exact hz ▸ zX.property
  have hBX : Bstar ⊆ X := by
    rw [hsetting.2.2.2.2.1]
    rintro x ⟨z, _, rfl⟩
    exact z.property
  have hqX : q1 ∈ X := hBX hsetting.2.2.2.2.2.1
  have hOldX : ∀ i h, ∀ x ∈ (Q i h).support, x ∈ X := by
    intro i h x hx
    rcases hQsupport i h hx with (hx | hx) | hx
    · exact hCX hx
    · exact hx ▸ hqX
    · exact hBX hx.1
  have hfar : (6 : ℕ∞) ≤ G.edist (q 0) (q (Fin.last 4)) := hdist 0 (Fin.last 4) (by decide)
  have hne : q 0 ≠ q (Fin.last 4) := by
    intro heq
    rw [heq, G.edist_self] at hfar
    norm_num at hfar
  have hnon : ¬ G.Adj (q 0) (q (Fin.last 4)) := by
    intro ha
    rw [G.edist_eq_one_iff_adj.mpr ha] at hfar
    norm_num at hfar
  have hKlen1 : (K (1 : Fin 5) 1).length = (Q 1 1).length := by
    calc
      (K (1 : Fin 5) 1).length = (K (1 : Fin 4).castSucc 1).length :=
        congrArg (fun i : Fin 5 => (K i 1).length) (by decide)
      _ = (Q 1 1).length := by simp only [K, Fin.lastCases_castSucc, Walk.length_copy]
  have hKlen3 : (K (3 : Fin 5) 1).length = (Q 3 1).length := by
    calc
      (K (3 : Fin 5) 1).length = (K (3 : Fin 4).castSucc 1).length :=
        congrArg (fun i : Fin 5 => (K i 1).length) (by decide)
      _ = (Q 3 1).length := by simp only [K, Fin.lastCases_castSucc, Walk.length_copy]
  have hKlen4 : (K (4 : Fin 5) 1).length = (R 1).length := by
    calc
      (K (4 : Fin 5) 1).length = (K (Fin.last 4) 1).length :=
        congrArg (fun i : Fin 5 => (K i 1).length) (by decide)
      _ = (R 1).length := by simp only [K, Fin.lastCases_last, Walk.length_copy]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [K, Fin.lastCases_last, Walk.isPath_copy] using (hR h).1
    · simpa only [K, Fin.lastCases_castSucc, Walk.isPath_copy] using (hQ j h).1
  · intro i h x hx
    revert hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [K, Fin.lastCases_last, Walk.support_copy] using hRX h x
    · simpa only [K, Fin.lastCases_castSucc, Walk.support_copy] using hOldX j h x
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [K, Fin.lastCases_last, Walk.length_copy] using hodd
    · simpa only [K, Fin.lastCases_castSucc, Walk.length_copy] using (hpar j).1
  · intro i
    fin_cases i
    · exact Or.inr (by change Even (K (1 : Fin 5) 1).length; rw [hKlen1]; exact heven2)
    · exact Or.inl (by change Even (K (1 : Fin 5) 1).length; rw [hKlen1]; exact heven2)
    · exact Or.inr (by change Even (K (3 : Fin 5) 1).length; rw [hKlen3]; exact heven4)
    · exact Or.inl (by change Even (K (3 : Fin 5) 1).length; rw [hKlen3]; exact heven4)
    · exact Or.inl (by change Even (K (4 : Fin 5) 1).length; rw [hKlen4]; exact heven)
  · intro choice
    obtain ⟨p, hp, hip, hsel⟩ := hselect (fun i => choice i.castSucc)
    let old : G.Walk (q 0) (q (Fin.last 4)) := p.copy hfirst.symm rfl
    have hold : old.toSubgraph = ⨆ i : Fin 4, (Q i (choice i.castSucc)).toSubgraph := by
      rw [chain_v2_copy_toSubgraph]
      exact hsel
    have hmem : ∀ x ∈ old.support, ∃ i : Fin 4, x ∈ (Q i (choice i.castSucc)).support := by
      intro x hx
      have hx' : x ∈ old.toSubgraph.verts := old.mem_verts_toSubgraph.mpr hx
      rw [hold, Subgraph.verts_iSup, Set.mem_iUnion] at hx'
      obtain ⟨i, hi⟩ := hx'
      exact ⟨i, (Q i (choice i.castSucc)).mem_verts_toSubgraph.mp hi⟩
    have hinter : ∀ x ∈ old.support, x ∈ (R (choice (Fin.last 4))).support →
        x = q 0 ∨ x = q (Fin.last 4) := by
      intro x hx hr
      obtain ⟨i, hi⟩ := hmem x hx
      exact hmeet _ i _ x hi hr
    have hnocross : ∀ x ∈ old.support, x ≠ q 0 → x ≠ q (Fin.last 4) →
        ∀ y ∈ (R (choice (Fin.last 4))).support, y ≠ q 0 → y ≠ q (Fin.last 4) → ¬ G.Adj x y := by
      intro x hx hx0 hxl y hy hy0 hyl
      obtain ⟨i, hi⟩ := hmem x hx
      exact hcross _ i _ x hi hx0 hxl y hy hy0 hyl
    obtain ⟨hcyc, hind⟩ := closing_append_isCycle_and_isInduced old (R (choice (Fin.last 4)))
      (by simpa only [old, Walk.isPath_copy] using hp) (hR _).1
      (by rw [chain_v2_copy_toSubgraph]; exact hip) (hR _).2 hne hnon hinter hnocross
    refine ⟨q 0, old.append (R (choice (Fin.last 4))), hcyc, hind, ?_⟩
    rw [Walk.toSubgraph_append, hold]
    rw [chain_v2_fin_iSup_split (fun i : Fin 5 => (K i (choice i)).toSubgraph)]
    simp only [K, Fin.lastCases_castSucc, Fin.lastCases_last, chain_v2_copy_toSubgraph]
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hdist i j hlt
    · rw [G.edist_comm]
      exact hdist j i hgt

end TPerfect.Internal
end
