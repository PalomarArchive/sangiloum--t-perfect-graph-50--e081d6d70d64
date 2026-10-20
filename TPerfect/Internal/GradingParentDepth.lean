module
public import TPerfect.ParentVertexCharacterization
import TPerfect.Internal.GradingMinima
import TPerfect.Internal.GradingFarLevels
import Mathlib.Tactic

public section
namespace TPerfect.Internal

theorem grading_plain_parent_depth_and_no_earlier_neighbor
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hp : is_plain G B C q hs z) :
    G.Adj (parentVertex G B C q hs L z hp).val z.val ∧
    internalDepth G C q hs.2.2.2 (parentVertex G B C q hs L z hp) =
      internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 1 ∧
    ∀ v : ↥(C ∪ {q}),
      internalDepth G C q hs.2.2.2 v ≤
        internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 2 →
      ¬ G.Adj v.val z.val := by
  classical
  let zU : ↥(C ∪ {q}) := ⟨z.val, Or.inl z.property.1⟩
  let qU : ↥(C ∪ {q}) := ⟨q, Or.inr (Set.mem_singleton q)⟩
  let t := internalDepth G C q hs.2.2.2 zU
  have ht : 6 ≤ t := by
    obtain ⟨p, hp⟩ := (hs.2.2.2 qU zU).exists_walk_length_eq_dist
    have hle := G.edist_le (p.map (SimpleGraph.Embedding.induce (C ∪ {q})).toHom)
    have hlen : p.length = t := hp
    simp only [SimpleGraph.Walk.length_map, hlen] at hle
    have hcast : (5 : ℕ∞) < (t : ℕ∞) := lt_of_lt_of_le z.property.2 hle
    exact_mod_cast hcast
  obtain ⟨i, ⟨hi, hmin⟩, he⟩ :=
    (TPerfect.parent_vertex_characterization G B C q hs L z hp _).mp rfl
  have hadj : G.Adj (parentVertex G B C q hs L z hp).val z.val := by
    rw [← he]
    exact hi
  obtain ⟨w, hw, hwt⟩ := grading_predecessor (G.induce (C ∪ {q})) hs.2.2.2 qU zU
    (show 0 < t by omega)
  change internalDepth G C q hs.2.2.2 w = t - 1 at hwt
  have hmax : t ≤ maxInternalDepth G C q hs.2.2.2 := by
    exact Finset.le_sup' (internalDepth G C q hs.2.2.2) (Finset.mem_univ zU)
  have hwmax : internalDepth G C q hs.2.2.2 w < maxInternalDepth G C q hs.2.2.2 := by
    omega
  let j := L.enumeration.symm ⟨w, hwmax⟩
  have hj : (L.enumeration j).val = w :=
    congrArg Subtype.val (L.enumeration.apply_symm_apply ⟨w, hwmax⟩)
  have hjadj : G.Adj (L.enumeration j).val.val z.val := by
    rw [hj]
    exact hw
  have hparent_le : internalDepth G C q hs.2.2.2 (L.enumeration i).val ≤ t - 1 := by
    by_contra h
    have hji : j < i := GradingListing.index_lt_of_depth_lt G C q hs.2.2.2 L j i
      (by rw [hj, hwt]; omega)
    exact (not_lt_of_ge (hmin j hjadj)) hji
  have hparent_dist := grading_adjacent_depth_diff_le_one G C q hs.2.2.2
    (L.enumeration i).val zU hi
  have hparent_depth : internalDepth G C q hs.2.2.2 (L.enumeration i).val = t - 1 := by
    change Nat.dist (internalDepth G C q hs.2.2.2 (L.enumeration i).val) t ≤ 1 at hparent_dist
    rw [Nat.dist_eq_sub_of_le (by omega)] at hparent_dist
    omega
  refine ⟨hadj, ?_, ?_⟩
  · rw [← he]
    exact hparent_depth
  · intro v hv hvz
    have hd := grading_adjacent_depth_diff_le_one G C q hs.2.2.2 v zU hvz
    change Nat.dist (internalDepth G C q hs.2.2.2 v) t ≤ 1 at hd
    change internalDepth G C q hs.2.2.2 v ≤ t - 2 at hv
    rw [Nat.dist_eq_sub_of_le (by omega)] at hd
    omega

end TPerfect.Internal
end
