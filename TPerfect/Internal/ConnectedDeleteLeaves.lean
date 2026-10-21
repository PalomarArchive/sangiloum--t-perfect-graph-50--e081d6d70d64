module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Removing any collection of leaves preserves connectivity of the remaining vertices. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- Vertices with at most one neighbor cannot be internal vertices of a simple path. -/
theorem connected_induce_compl_of_at_most_one_neighbor {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (L : Set V)
    (hleaf : ∀ x ∈ L, ∀ y z, G.Adj x y → G.Adj x z → y = z)
    (hn : Lᶜ.Nonempty) : (G.induce Lᶜ).Connected := by
  classical
  let : Nonempty ↥(Lᶜ) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, hp⟩ := hc.exists_isPath a.val b.val
  have havoid : ∀ x ∈ p.support, x ∈ Lᶜ := by
    intro x hx hxL
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [← hi] at hxL
    have hi0 : i ≠ 0 := by
      intro he
      exact a.property (by simpa only [he, Walk.getVert_zero] using hxL)
    have hilt : i < p.length := by
      by_contra he
      have hei : i = p.length := by omega
      exact b.property (by simpa only [hei, Walk.getVert_length] using hxL)
    have hadj1 : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have h := (p.adj_getVert_succ (by omega : i - 1 < p.length)).symm
      simpa only [show i - 1 + 1 = i by omega] using h
    have hadj2 : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hilt
    have he := hleaf _ hxL _ _ hadj1 hadj2
    have heidx := hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) he
    omega
  exact (p.induce Lᶜ havoid).reachable

end TPerfect.Internal
end
