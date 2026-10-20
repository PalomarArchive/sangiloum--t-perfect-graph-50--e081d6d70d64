module
public import TPerfect.GradingListing

@[expose] public section
namespace TPerfect

theorem internal_depth_eq_edist {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected) (v : ↥(C ∪ {q})) :
    (internalDepth G C q hconn v : ℕ∞) =
      (G.induce (C ∪ {q})).edist ⟨q, Or.inr (Set.mem_singleton q)⟩ v :=
  (hconn _ v).coe_dist_eq_edist

theorem max_internal_depth_characterization {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected) (d : ℕ) :
    d = maxInternalDepth G C q hconn ↔
      (∀ v : ↥(C ∪ {q}), internalDepth G C q hconn v ≤ d) ∧
      ∃ v : ↥(C ∪ {q}), internalDepth G C q hconn v = d := by
  classical
  let hne : (Finset.univ : Finset ↥(C ∪ {q})).Nonempty :=
    ⟨⟨q, Or.inr (Set.mem_singleton q)⟩, Finset.mem_univ _⟩
  constructor
  · rintro rfl
    constructor
    · intro v
      exact Finset.le_sup' _ (Finset.mem_univ v)
    · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' hne (internalDepth G C q hconn)
      exact ⟨v, hv.symm⟩
  · rintro ⟨hbound, v, hv⟩
    apply le_antisymm
    · rw [← hv]
      exact Finset.le_sup' _ (Finset.mem_univ v)
    · exact Finset.sup'_le hne _ (fun v _ => hbound v)

theorem GradingListing.index_lt_of_depth_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected)
    (L : GradingListing G C q hconn) (i j : Fin L.length)
    (h : internalDepth G C q hconn (L.enumeration i).val <
      internalDepth G C q hconn (L.enumeration j).val) : i < j := by
  apply lt_of_not_ge
  intro hji
  exact (not_le_of_gt h) (L.depth_monotone hji)

theorem nonempty_grading_listing {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected) :
    Nonempty (GradingListing G C q hconn) := by
  classical
  let A := {v : ↥(C ∪ {q}) //
    internalDepth G C q hconn v < maxInternalDepth G C q hconn}
  let depth : A → ℕ := fun v => internalDepth G C q hconn v.val
  let xs : List A := Finset.univ.toList
  let ys := xs.mergeSort (fun a b => decide (depth a ≤ depth b))
  have hperm : ys.Perm xs := List.mergeSort_perm _ _
  have hnd : ys.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem : ∀ a : A, a ∈ ys := by
    intro a
    apply hperm.mem_iff.mpr
    exact Finset.mem_toList.mpr (Finset.mem_univ a)
  have hsorted : ys.Pairwise (fun a b => depth a ≤ depth b) := by
    have h := List.pairwise_mergeSort
      (le := fun a b : A => decide (depth a ≤ depth b))
      (by intro a b c hab hbc; simpa using le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      xs
    simpa only [decide_eq_true_eq] using h
  refine ⟨⟨ys.length, hnd.getEquivOfForallMemList ys hmem, ?_⟩⟩
  intro i j hij
  obtain rfl | hij := eq_or_lt_of_le hij
  · exact le_rfl
  · exact List.pairwise_iff_get.mp hsorted i j hij

end TPerfect
end
