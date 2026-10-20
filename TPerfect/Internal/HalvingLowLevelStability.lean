module

public import TPerfect.OddGirthAtLeast
import TPerfect.Internal.OddClosedWalk

/-! Stability of the first seven distance levels from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- In a connected graph of odd girth at least fifteen, levels zero through six are stable. -/
theorem halving_low_level_stability {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (v : V)
    (hodd : OddGirthAtLeast G 15) (i : ℕ) (hi : i ≤ 6) :
    G.IsIndepSet {x | G.dist v x = i} := by
  apply (SimpleGraph.isIndepSet_iff G).mpr
  intro x hx y hy _ hxy
  change G.dist v x = i at hx
  change G.dist v y = i at hy
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v x
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist v y
  let w : G.Walk v v := p.append (SimpleGraph.Walk.cons hxy q.reverse)
  have hwlen : w.length = 2 * i + 1 := by
    dsimp only [w]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse, hp, hq, hx, hy]
    omega
  have hwodd : Odd w.length := by
    rw [hwlen]
    exact ⟨i, by omega⟩
  obtain ⟨u, c, hc, hco, hcl⟩ := exists_odd_cycle_le_of_odd_closed_walk G w hwodd
  have hcmin : 15 ≤ c.length := hodd u c hc hco
  omega

end TPerfect.Internal
end
