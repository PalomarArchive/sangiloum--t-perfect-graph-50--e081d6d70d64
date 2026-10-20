module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Minimal

/-! Every component after deleting a nonterminal of a minimal induced connector meets the terminals. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- A component of a minimal connector after deletion of a nonterminal contains a terminal. -/
theorem minimal_connector_terminal_branch {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hc : G.Connected)
    (hmin : Minimal (fun U : Finset V => S ⊆ U ∧
      (G.induce (U : Set V)).Connected) Finset.univ)
    (v : V) (hv : v ∉ S)
    (d : (G.induce {x | x ≠ v}).ConnectedComponent) :
    ∃ (t : V) (_ht : t ∈ S) (htv : t ≠ v),
      (G.induce {x | x ≠ v}).connectedComponentMk ⟨t, htv⟩ = d := by
  classical
  by_contra hnone
  let D := G.induce {x | x ≠ v}
  let K : Set V := {x | ∀ hx : x ≠ v, D.connectedComponentMk ⟨x, hx⟩ ≠ d}
  have hvK : v ∈ K := fun h => (h rfl).elim
  have hSK : ∀ t ∈ S, t ∈ K := by
    intro t ht htv he
    have htv' : t ≠ v := fun h => hv (h ▸ ht)
    exact hnone ⟨t, ht, htv', he⟩
  have hreach : ∀ x : K, (G.induce K).Reachable x ⟨v, hvK⟩ := by
    intro x
    obtain ⟨p, hp⟩ := hc.exists_isPath x.val v
    have hpK : ∀ y ∈ p.support, y ∈ K := by
      intro y hy hyv hey
      have havoid : ∀ z ∈ (p.takeUntil y hy).support, z ≠ v := by
        intro z hz he
        exact Walk.endpoint_notMem_support_takeUntil hp hy hyv.symm (he ▸ hz)
      have hxy := (p.takeUntil y hy).induce {z | z ≠ v} havoid
      have hexy : D.connectedComponentMk ⟨x.val, havoid _ (p.takeUntil y hy).start_mem_support⟩ =
          D.connectedComponentMk ⟨y, hyv⟩ :=
        ConnectedComponent.sound hxy.reachable
      exact x.property _ (hexy.trans hey)
    exact (p.induce K hpK).reachable
  have hK : (G.induce K).Connected := by
    letI : Nonempty K := ⟨⟨v, hvK⟩⟩
    exact ⟨fun x y => (hreach x).trans (hreach y).symm⟩
  let U : Finset V := K.toFinset
  have hSU : S ⊆ U := by
    intro t ht
    exact Set.mem_toFinset.mpr (hSK t ht)
  have hU : (G.induce (U : Set V)).Connected := by
    have he : (U : Set V) = K := Set.coe_toFinset K
    rw [he]
    exact hK
  have hback : Finset.univ ⊆ U := hmin.2 ⟨hSU, hU⟩ (Finset.subset_univ U)
  obtain ⟨t, ht⟩ := d.exists_rep
  have htK : t.val ∈ K := Set.mem_toFinset.mp (hback (Finset.mem_univ t.val))
  exact htK t.property ht

end TPerfect.Internal
end
