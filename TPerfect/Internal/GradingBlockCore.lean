module

public import TPerfect.OddGirthAtLeast
import TPerfect.Internal.OddClosedWalk

/-! Graph cores of the Blocks proof in the source manuscript.

These conditional internal lemmas use explicit adjacency data. They do not
define blocks or choose parent, key, or witness vertices.
-/

public section

namespace TPerfect.Internal

open SimpleGraph

/-- Two vertices adjacent to a common parent have an even walk of length at most
two between them and are nonadjacent when the odd girth is at least fifteen. -/
theorem exists_even_walk_le_two_and_not_adj_of_common_parent
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hg : OddGirthAtLeast G 15) {z z' m : V}
    (hmz : G.Adj m z) (hmz' : G.Adj m z') :
    (∃ p : G.Walk z z', Even p.length ∧ p.length ≤ 2) ∧ ¬ G.Adj z z' := by
  let p : G.Walk z z' := .cons hmz.symm (.cons hmz' .nil)
  have hp : p.length = 2 := by simp only [p, Walk.length_cons, Walk.length_nil]
  refine ⟨⟨p, ?_, hp.le⟩, ?_⟩
  · rw [hp]
    decide
  · intro hzz'
    let w : G.Walk z z := .cons hzz' (.cons hmz'.symm (.cons hmz .nil))
    have hw : w.length = 3 := by simp only [w, Walk.length_cons, Walk.length_nil]
    have ho : Odd w.length := by rw [hw]; decide
    obtain ⟨u, c, hc, hoc, hle⟩ := exists_odd_cycle_le_of_odd_closed_walk G w ho
    have hg' := hg u c hc hoc
    omega

/-- Two vertices joined through witnesses to a common key have an even walk of
length at most four between them and are nonadjacent when the odd girth is at
least fifteen. The witnesses need not be distinct. -/
theorem exists_even_walk_le_four_and_not_adj_of_common_key
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hg : OddGirthAtLeast G 15) {z z' m b b' : V}
    (hbz : G.Adj b z) (hmb : G.Adj m b)
    (hbz' : G.Adj b' z') (hmb' : G.Adj m b') :
    (∃ p : G.Walk z z', Even p.length ∧ p.length ≤ 4) ∧ ¬ G.Adj z z' := by
  let p : G.Walk z z' := .cons hbz.symm (.cons hmb.symm (.cons hmb' (.cons hbz' .nil)))
  have hp : p.length = 4 := by simp only [p, Walk.length_cons, Walk.length_nil]
  refine ⟨⟨p, ?_, hp.le⟩, ?_⟩
  · rw [hp]
    decide
  · intro hzz'
    let w : G.Walk z z :=
      .cons hzz' (.cons hbz'.symm (.cons hmb'.symm (.cons hmb (.cons hbz .nil))))
    have hw : w.length = 5 := by simp only [w, Walk.length_cons, Walk.length_nil]
    have ho : Odd w.length := by rw [hw]; decide
    obtain ⟨u, c, hc, hoc, hle⟩ := exists_odd_cycle_le_of_odd_closed_walk G w ho
    have hg' := hg u c hc hoc
    omega

end TPerfect.Internal

end
