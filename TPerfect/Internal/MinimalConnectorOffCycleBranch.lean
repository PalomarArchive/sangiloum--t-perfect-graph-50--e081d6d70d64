module

public import TPerfect.Internal.CycleVertexDeletionConnected
public import TPerfect.Internal.MinimalConnectorTerminalBranches

/-! A nonterminal cycle vertex in a minimal connector has a terminal branch off the cycle. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- Deleting a nonterminal cycle vertex separates some terminal from every remaining cycle vertex. -/
theorem minimal_connector_off_cycle_branch {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hc : G.Connected)
    (hmin : Minimal (fun U : Finset V => S ⊆ U ∧
      (G.induce (U : Set V)).Connected) Finset.univ)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle)
    (v : V) (hvC : v ∈ C.support) (hvS : v ∉ S) :
    ∃ (t : V) (_ht : t ∈ S) (htv : t ≠ v),
      ∀ (w : V) (_hw : w ∈ C.support) (hwv : w ≠ v),
        ¬ (G.induce {x | x ≠ v}).Reachable ⟨t, htv⟩ ⟨w, hwv⟩ := by
  classical
  let D := G.induce {x | x ≠ v}
  have hD : ¬ D.Connected := by
    intro hconn
    let U : Finset V := ({x | x ≠ v} : Set V).toFinset
    have hSU : S ⊆ U := by
      intro t ht
      exact Set.mem_toFinset.mpr (fun he => hvS (he ▸ ht))
    have hU : (G.induce (U : Set V)).Connected := by
      rw [show (U : Set V) = {x | x ≠ v} from Set.coe_toFinset _]
      exact hconn
    have hback := hmin.2 ⟨hSU, hU⟩ (Finset.subset_univ U)
    exact Set.mem_toFinset.mp (hback (Finset.mem_univ v)) rfl
  let K : Set V := {x | x ∈ C.support ∧ x ≠ v}
  have hK : (G.induce K).Connected := cycle_vertex_deletion_connected G C hC v hvC
  obtain ⟨b⟩ := hK.nonempty
  let f : G.induce K →g D :=
    ⟨fun x => ⟨x.val, x.property.2⟩, fun h => h⟩
  have hex : ∃ x, ¬ D.Reachable x (f b) := by
    by_contra hn
    have hall : ∀ x, D.Reachable x (f b) := by
      intro x
      by_contra hx
      exact hn ⟨x, hx⟩
    letI : Nonempty {x | x ≠ v} := ⟨f b⟩
    exact hD ⟨fun x y => (hall x).trans (hall y).symm⟩
  obtain ⟨x, hx⟩ := hex
  obtain ⟨t, ht, htv, hcomp⟩ := minimal_connector_terminal_branch G S hc hmin v hvS
    (D.connectedComponentMk x)
  refine ⟨t, ht, htv, ?_⟩
  intro w hw hwv htw
  have htx : D.Reachable ⟨t, htv⟩ x := ConnectedComponent.exact hcomp
  have hwb : D.Reachable ⟨w, hwv⟩ (f b) := (hK ⟨w, hw, hwv⟩ b).map f
  exact hx (htx.symm.trans (htw.trans hwb))

end TPerfect.Internal
end
