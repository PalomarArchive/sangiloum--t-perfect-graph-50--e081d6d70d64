module

public import TPerfect.ClosedBall
public import TPerfect.OddGirthAtLeast
import TPerfect.Internal.OddClosedWalk
import TPerfect.Internal.JointComponentAnchors
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Odd distances to component anchors in the joint lemma, the source manuscript. -/

public section

namespace TPerfect.Internal

open SimpleGraph

/-- A vertex of the component adjacent to W has odd ambient distance at most five
from its selected anchor, and belongs to the anchor's radius-k ball. -/
theorem joint_odd_neighbours {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℤ)
    (hk : 5 ≤ k) (hodd : OddGirthAtLeast G (2*k+3).toNat)
    (S : Set V) (W : Set S)
    (heven : ∀ a b : W, ∃ p : G.Walk a.val.val b.val.val,
      Even p.length ∧ p.length ≤ 4)
    (K : ((G.induce S).induce Wᶜ).ConnectedComponent) (q : W)
    (_hanchor : ∃ y : ↥(Wᶜ), y ∈ K.supp ∧ G.Adj q.val.val y.val.val)
    (z : ↥(Wᶜ)) (_hz : z ∈ K.supp)
    (hzw : ∃ w : W, G.Adj w.val.val z.val.val) :
    Odd (G.dist q.val.val z.val.val) ∧ G.dist q.val.val z.val.val ≤ 5 ∧
      z.val.val ∈ closedBall G q.val.val k.toNat := by
  obtain ⟨w, hw⟩ := hzw
  obtain ⟨p, hp, hplen⟩ := heven q w
  let r := p.append hw.toWalk
  have hrlen : r.length = p.length + 1 := by
    rw [Walk.length_append]
    rfl
  have hr : Odd r.length := by
    rw [hrlen]
    exact hp.add_odd (by decide : Odd (1 : ℕ))
  have hrle : r.length ≤ 5 := by omega
  have hdle : G.dist q.val.val z.val.val ≤ 5 := (dist_le r).trans hrle
  have hdodd : Odd (G.dist q.val.val z.val.val) := by
    by_contra hnodd
    have hdeven : Even (G.dist q.val.val z.val.val) := by
      apply Nat.even_iff.mpr
      have hn : G.dist q.val.val z.val.val % 2 ≠ 1 :=
        fun h => hnodd (Nat.odd_iff.mpr h)
      omega
    have hdmod := Nat.even_iff.mp hdeven
    obtain ⟨a, ha⟩ := r.reachable.exists_walk_length_eq_dist
    have hclosed : Odd (a.append r.reverse).length := by
      rw [Walk.length_append, Walk.length_reverse, ha]
      exact hdeven.add_odd hr
    obtain ⟨u, c, hc, hco, hclen⟩ :=
      exists_odd_cycle_le_of_odd_closed_walk G (a.append r.reverse) hclosed
    have hbound := hodd u c hc hco
    simp only [Walk.length_append, Walk.length_reverse, ha] at hclen
    omega
  refine ⟨hdodd, hdle, ?_⟩
  change G.edist q.val.val z.val.val ≤ (k.toNat : ℕ∞)
  rw [← r.reachable.coe_dist_eq_edist]
  exact_mod_cast (show G.dist q.val.val z.val.val ≤ k.toNat by omega)

/-- The component-anchor choice supplies one family carrying all the odd-neighbour
conclusions simultaneously. -/
theorem joint_component_anchors_with_odd_neighbours {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k c : ℤ) (hk : 5 ≤ k) (hc : 2 ≤ c)
    (hodd : OddGirthAtLeast G (2*k+3).toNat)
    (S : Set V) (hconn : (G.induce S).Connected)
    (W : Set S) (hne : W.Nonempty) (hind : (G.induce S).IsIndepSet W)
    (hchi : ((c + 1).toNat : ℕ∞) ≤ (G.induce S).chromaticNumber)
    (heven : ∀ a b : W, ∃ p : G.Walk a.val.val b.val.val,
      Even p.length ∧ p.length ≤ 4) :
    Nonempty ↥(Wᶜ) ∧
    ∃ q : ((G.induce S).induce Wᶜ).ConnectedComponent → W,
      (∀ K, ∃ y : ↥(Wᶜ), y ∈ K.supp ∧ G.Adj (q K).val.val y.val.val) ∧
      (∀ K, ∀ z : ↥(Wᶜ), z ∈ K.supp →
        (∃ w : W, G.Adj w.val.val z.val.val) →
        Odd (G.dist (q K).val.val z.val.val) ∧
        G.dist (q K).val.val z.val.val ≤ 5 ∧
        z.val.val ∈ closedBall G (q K).val.val k.toNat) := by
  obtain ⟨hcomplement, _, q, hq⟩ :=
    joint_component_anchors G c hc S hconn W hne hind hchi
  refine ⟨hcomplement, q, hq, ?_⟩
  intro K z hz hzw
  exact joint_odd_neighbours G k hk hodd S W heven K (q K) (hq K) z hz hzw

end TPerfect.Internal
