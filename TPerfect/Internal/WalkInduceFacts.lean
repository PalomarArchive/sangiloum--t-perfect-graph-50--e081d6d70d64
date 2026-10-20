module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Exact length and cycle preservation when restricting actual supported walks. -/
public section
namespace TPerfect.Internal
open SimpleGraph

theorem walk_induce_length {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (S : Set V) (hs : ∀ x ∈ p.support, x ∈ S) :
    (p.induce S hs).length = p.length := by
  have hm := Walk.map_induce p hs
  have hl := congrArg Walk.length hm
  simpa only [Walk.length_map] using hl

theorem walk_induce_isCycle {V : Type*} {G : SimpleGraph V} {a : V}
    (p : G.Walk a a) (S : Set V) (hs : ∀ x ∈ p.support, x ∈ S)
    (hc : p.IsCycle) : (p.induce S hs).IsCycle := by
  apply (Walk.map_isCycle_iff_of_injective (f := (Embedding.induce S).toHom)
    Subtype.val_injective).mp
  simpa only [Walk.map_induce] using hc

theorem walk_induce_append {V : Type*} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) (S : Set V)
    (hp : ∀ x ∈ p.support, x ∈ S) (hq : ∀ x ∈ q.support, x ∈ S) :
    (p.induce S hp).append (q.induce S hq) =
      (p.append q).induce S (by intro x hx; simp only [Walk.mem_support_append_iff] at hx; rcases hx with h|h;
                                exact hp x h; exact hq x h) := by
  apply Walk.map_injective_of_injective (f := (Embedding.induce S).toHom)
    Subtype.val_injective
  simp only [Walk.map_append, Walk.map_induce]

end TPerfect.Internal
end
