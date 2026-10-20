module
public import TPerfect.Extension
public import TPerfect.PositivePartialRopeV2
import TPerfect.Internal.PositiveChainV2
import TPerfect.Internal.PositiveChainV2Assembly

/-! Ordered selected-prefix induction step for the cyclic rope construction. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- Append an actual extension path to an actual selected prefix.
The prefix hypotheses are internal induction state, not source rope premises. -/
theorem positive_chain_selected_append {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (ρ : {n : ℕ // 1 ≤ n ∧ n ≤ 4})
    (q : Fin (ρ.val + 1) → V)
    (Q : (i : Fin ρ.val) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C B' C' : Set V) (q' : V)
    (paths : Finset (G.Walk (q (Fin.last ρ.val)) q'))
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ρ q Q B C)
    (hext : is_extension G B C (q (Fin.last ρ.val)) B' C' q' paths)
    (choice : Fin ρ.val → Fin 2)
    (p : G.Walk q1 (q (Fin.last ρ.val)))
    (hp : p.IsPath) (hip : p.toSubgraph.IsInduced)
    (hold : p.toSubgraph = ⨆ i : Fin ρ.val, (Q i (choice i)).toSubgraph)
    (R : G.Walk (q (Fin.last ρ.val)) q') (hR : R ∈ paths) :
    (p.append R).IsPath ∧ (p.append R).toSubgraph.IsInduced := by
  classical
  have hsupport : ∀ x ∈ p.support, ∃ i : Fin ρ.val, x ∈ (Q i (choice i)).support := by
    intro x hx
    have hv := p.mem_verts_toSubgraph.mpr hx
    rw [hold, Subgraph.verts_iSup, Set.mem_iUnion] at hv
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, (Q i (choice i)).mem_verts_toSubgraph.mp hi⟩
  have hsep := positive_chain_v2_separation G X o s Cstar Bstar q1 ρ q Q
    B C B' C' q' paths hpartial hext R hR
  have hdata := hext.2.2.2.2.2.2.2.2.2 R hR
  constructor
  · apply chain_v2_append_isPath p R hp hdata.1
    intro x hx hxR
    obtain ⟨i, hi⟩ := hsupport x hx
    exact hsep.1 x ⟨i, choice i, hi⟩ hxR
  · apply chain_v2_append_isInduced p R hip hdata.2.1
    intro x hx hxe y hy hye
    obtain ⟨i, hi⟩ := hsupport x hx
    exact hsep.2 x ⟨i, choice i, hi⟩ hxe y hy hye

end TPerfect.Internal
end
