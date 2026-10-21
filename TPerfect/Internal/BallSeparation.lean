module

public import TPerfect.ClosedBall

/-! Distance separation of the opposite-parity part of a closed ball.

This is the separation step in the source manuscript.
-/

public section

namespace TPerfect.Internal

/-- The opposite-parity inner part of a ball is anticomplete to its far part. -/
theorem ball_parity_separation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (C : Set V) (q : V) :
    let I : Set V := {x | x ∈ C ∩ TPerfect.closedBall G q k ∧
      G.dist q x % 2 ≠ k % 2}
    let F : Set V := C \ TPerfect.closedBall G q k
    (∀ x ∈ I, G.dist q x ≤ k - 1) ∧
    (∀ y ∈ F, ((k + 1 : ℕ) : ℕ∞) ≤ G.edist q y) ∧
    (∀ x ∈ I, ∀ y ∈ F, ¬G.Adj x y) := by
  dsimp only
  have inner_lt (x : V)
      (hx : x ∈ C ∩ TPerfect.closedBall G q k ∧ G.dist q x % 2 ≠ k % 2) :
      G.dist q x < k := by
    have hball : G.edist q x ≤ (k : ℕ∞) := hx.1.2
    have hdist : G.dist q x ≤ k := ENat.toNat_le_of_le_natCast hball
    have hne : G.dist q x ≠ k := fun h => hx.2 (congrArg (fun n : ℕ => n % 2) h)
    exact Nat.lt_of_le_of_ne hdist hne
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hlt := inner_lt x hx
    omega
  · intro y hy
    have hfar : ¬G.edist q y ≤ (k : ℕ∞) := hy.2
    have hlt : (k : ℕ∞) < G.edist q y := lt_of_not_ge hfar
    rw [ENat.natCast_add]
    exact (ENat.add_one_le_iff (ENat.natCast_ne_top k)).mpr hlt
  · intro x hx y hy hxy
    have hball : G.edist q x ≤ (k : ℕ∞) := hx.1.2
    have hr : G.Reachable q x := G.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hball)
    have hstep : G.dist q x + 1 ≤ k := inner_lt x hx
    have hfar_ball : G.edist q y ≤ (k : ℕ∞) := calc
      G.edist q y ≤ G.edist q x + G.edist x y := G.edist_triangle
      _ = ((G.dist q x + 1 : ℕ) : ℕ∞) := by
        rw [← hr.coe_dist_eq_edist, SimpleGraph.edist_eq_one_iff_adj.mpr hxy,
          ENat.natCast_add, ENat.natCast_one]
      _ ≤ (k : ℕ∞) := ENat.natCast_le_natCast.mpr hstep
    exact hy.2 hfar_ball

end TPerfect.Internal
end
