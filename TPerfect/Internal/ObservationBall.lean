module
public import TPerfect.OddGirthAtLeast
public import TPerfect.ClosedBall
import TPerfect.Internal.OddClosedWalk
import TPerfect.Internal.DistanceBound

/-! The parity colouring of a ball, from the source manuscript. -/

public section
namespace TPerfect.Internal

private theorem ball_reachable_and_dist_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (v x : V) (hx : x ∈ closedBall G v k) :
    G.Reachable v x ∧ G.dist v x ≤ k := by
  have he : G.edist v x ≤ (k : ℕ∞) := hx
  have hr := G.reachable_of_edist_ne_top (ne_top_of_le_ne_top (by simp) he)
  refine ⟨hr, ?_⟩
  rw [← hr.coe_dist_eq_edist] at he
  exact_mod_cast he

private theorem parity_ne_of_adj_in_ball {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (v : V) (hodd : OddGirthAtLeast G (2 * k + 3))
    {x y : V} (hx : x ∈ closedBall G v k) (hy : y ∈ closedBall G v k)
    (hxy : G.Adj x y) : G.dist v x % 2 ≠ G.dist v y % 2 := by
  intro heq
  obtain ⟨hxr, hxl⟩ := ball_reachable_and_dist_le G k v x hx
  obtain ⟨hyr, hyl⟩ := ball_reachable_and_dist_le G k v y hy
  obtain ⟨h₁, h₂⟩ := dist_le_add_one_and_dist_le_add_one_of_adj G hxr hyr hxy
  have hd : G.dist v x = G.dist v y := by omega
  obtain ⟨p, hp⟩ := hxr.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hyr.exists_walk_length_eq_dist
  let w := p.append (SimpleGraph.Walk.cons hxy q.reverse)
  have hw : Odd w.length := by
    apply Nat.odd_iff.mpr
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hp, hq, hd]
    omega
  obtain ⟨u, c, hc, hco, hcl⟩ := exists_odd_cycle_le_of_odd_closed_walk G w hw
  have hlo := hodd u c hc hco
  have hlen : w.length ≤ 2 * k + 1 := by
    simp only [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hp, hq]
    omega
  omega

/-- The even and odd ambient-distance classes are stable and colour the ball. -/
theorem ball_parity_indep_and_chromatic_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (v : V)
    (hodd : TPerfect.OddGirthAtLeast G (2 * k + 3)) :
    G.IsIndepSet {w | w ∈ TPerfect.closedBall G v k ∧ Even (G.dist v w)} ∧
    G.IsIndepSet {w | w ∈ TPerfect.closedBall G v k ∧ Odd (G.dist v w)} ∧
    (G.induce (TPerfect.closedBall G v k)).chromaticNumber ≤ 2 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply G.isIndepSet_iff.mpr
    intro x hx y hy _ hxy
    apply parity_ne_of_adj_in_ball G k v hodd hx.1 hy.1 hxy
    rw [Nat.even_iff.mp hx.2, Nat.even_iff.mp hy.2]
  · apply G.isIndepSet_iff.mpr
    intro x hx y hy _ hxy
    apply parity_ne_of_adj_in_ball G k v hodd hx.1 hy.1 hxy
    rw [Nat.odd_iff.mp hx.2, Nat.odd_iff.mp hy.2]
  · apply SimpleGraph.Colorable.chromaticNumber_le
    refine ⟨SimpleGraph.Coloring.mk
      (fun x => (⟨G.dist v x.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) ?_⟩
    intro x y hxy heq
    exact parity_ne_of_adj_in_ball G k v hodd x.property y.property hxy
      (congrArg Fin.val heq)

end TPerfect.Internal
end
