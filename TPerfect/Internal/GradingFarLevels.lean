module
public import TPerfect.Internal.GradingListingFacts
public import TPerfect.ClosedBall
import TPerfect.Internal.HalvingLevelAdjacency

/-! Internal distance facts for the grading section of the source manuscript. -/

@[expose] public section



namespace TPerfect.Internal

theorem grading_internal_ambient_edist_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected)
    (v : ↥(C ∪ {q})) :
    G.edist q v.val ≤ (TPerfect.internalDepth G C q hconn v : ℕ∞) := by
  let qU : ↥(C ∪ {q}) := ⟨q, Or.inr (Set.mem_singleton q)⟩
  obtain ⟨p, hp⟩ := (hconn qU v).exists_walk_length_eq_dist
  let p' : G.Walk q v.val := p.map (SimpleGraph.Embedding.induce (C ∪ {q})).toHom
  calc
    G.edist q v.val ≤ (p'.length : ℕ∞) := G.edist_le p'
    _ = (TPerfect.internalDepth G C q hconn v : ℕ∞) := by
      change ((p.map (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).length : ℕ∞) =
        ((G.induce (C ∪ {q})).dist qU v : ℕ∞)
      rw [SimpleGraph.Walk.length_map]
      exact congrArg (fun n : ℕ => (n : ℕ∞)) hp

theorem grading_far_internal_depth_ge_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected)
    (z : ↥(C \ TPerfect.closedBall G q 5)) :
    6 ≤ TPerfect.internalDepth G C q hconn ⟨z.val, Or.inl z.property.1⟩ := by
  have hfar : ¬ G.edist q z.val ≤ (5 : ℕ∞) := z.property.2
  have hle := grading_internal_ambient_edist_le G C q hconn
    (⟨z.val, Or.inl z.property.1⟩ : ↥(C ∪ {q}))
  by_contra h
  have hd : TPerfect.internalDepth G C q hconn
      (⟨z.val, Or.inl z.property.1⟩ : ↥(C ∪ {q})) ≤ 5 := by omega
  apply hfar
  calc
    G.edist q z.val ≤ (TPerfect.internalDepth G C q hconn
      (⟨z.val, Or.inl z.property.1⟩ : ↥(C ∪ {q})) : ℕ∞) := hle
    _ ≤ (5 : ℕ∞) := by exact_mod_cast hd

end TPerfect.Internal

namespace TPerfect.Internal

theorem grading_ambient_reachable {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected)
    (v : ↥(C ∪ {q})) :
    G.Reachable q v.val := by
  let qU : ↥(C ∪ {q}) := ⟨q, Or.inr (Set.mem_singleton q)⟩
  obtain ⟨p⟩ := hconn qU v
  exact ⟨p.map (SimpleGraph.Embedding.induce (C ∪ {q})).toHom⟩

theorem grading_far_ambient_dist_ge_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected)
    (z : ↥(C \ TPerfect.closedBall G q 5)) :
    6 ≤ G.dist q z.val := by
  have hreach := grading_ambient_reachable G C q hconn
    (⟨z.val, Or.inl z.property.1⟩ : ↥(C ∪ {q}))
  have hfar : ¬ G.edist q z.val ≤ (5 : ℕ∞) := z.property.2
  by_contra h
  have hd : G.dist q z.val ≤ 5 := by omega
  apply hfar
  rw [← hreach.coe_dist_eq_edist]
  exact_mod_cast hd

theorem grading_max_internal_depth_ge_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected)
    (hfar : (C \ TPerfect.closedBall G q 5).Nonempty) :
    6 ≤ TPerfect.maxInternalDepth G C q hconn := by
  classical
  obtain ⟨z, hz⟩ := hfar
  let zF : ↥(C \ TPerfect.closedBall G q 5) := ⟨z, hz⟩
  let zU : ↥(C ∪ {q}) := ⟨z, Or.inl hz.1⟩
  have h6 : 6 ≤ TPerfect.internalDepth G C q hconn zU :=
    grading_far_internal_depth_ge_six G C q hconn zF
  have hmax : TPerfect.internalDepth G C q hconn zU ≤
      TPerfect.maxInternalDepth G C q hconn :=
    Finset.le_sup' _ (Finset.mem_univ zU)
  exact h6.trans hmax

theorem grading_adjacent_depth_diff_le_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (hconn : (G.induce (C ∪ {q})).Connected)
    (u v : ↥(C ∪ {q})) (huv : G.Adj u.val v.val) :
    Nat.dist (TPerfect.internalDepth G C q hconn u)
      (TPerfect.internalDepth G C q hconn v) ≤ 1 := by
  classical
  exact (halving_level_adjacency (G.induce (C ∪ {q})) hconn
    (⟨q, Or.inr (Set.mem_singleton q)⟩ : ↥(C ∪ {q}))).1 u v huv

end TPerfect.Internal

end
