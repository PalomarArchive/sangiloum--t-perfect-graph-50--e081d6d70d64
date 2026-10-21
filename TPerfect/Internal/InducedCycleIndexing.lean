module
public import TPerfect.OddWheel
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Exact cyclic indexing of an induced walk and the universal-hub wheel base. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- Distinct half-open positions on an actual cycle name distinct vertices. -/
theorem cycle_getVert_injective {V : Type*} {G : SimpleGraph V} {a : V}
    (C : G.Walk a a) (hc : C.IsCycle) :
    Function.Injective (fun i : Fin C.length => C.getVert i.val) := by
  intro i j he
  apply Fin.ext
  exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) he

/-- The half-open cycle indexing enumerates exactly the actual support. -/
theorem cycle_mem_support_iff_getVert {V : Type*} {G : SimpleGraph V} {a : V}
    (C : G.Walk a a) (hc : C.IsCycle) (x : V) :
    x ∈ C.support ↔ ∃ i : Fin C.length, x = C.getVert i.val := by
  constructor
  · intro hx
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases he : i = C.length
    · refine ⟨⟨0, by have := hc.three_le_length; omega⟩, ?_⟩
      simpa only [he, Walk.getVert_length, Walk.getVert_zero] using hi.symm
    · exact ⟨⟨i, by omega⟩, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact C.getVert_mem_support _

private theorem cycleGraph_adj_successor {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  simp only [add_comm, or_comm]

private theorem cycle_getVert_successor {V : Type*} {G : SimpleGraph V} {a : V}
    (C : G.Walk a a) [NeZero C.length] (hc : C.IsCycle) (i : Fin C.length) :
    C.getVert (i + 1).val = C.getVert (i.val + 1) := by
  have hn := hc.three_le_length
  have hval : (i + 1).val = (i.val + 1) % C.length := by
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < C.length by omega)]
  rw [hval]
  by_cases hi : i.val + 1 < C.length
  · rw [Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = C.length := by omega
    simp only [he, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

/-- Ambient adjacency along an induced cycle is exactly cyclic successor adjacency. -/
theorem induced_cycle_getVert_adj_iff {V : Type*} {G : SimpleGraph V} {a : V}
    (C : G.Walk a a) (hc : C.IsCycle) (hi : C.toSubgraph.IsInduced)
    (i j : Fin C.length) :
    G.Adj (C.getVert i.val) (C.getVert j.val) ↔ (cycleGraph C.length).Adj i j := by
  let : NeZero C.length := ⟨by have := hc.three_le_length; omega⟩
  rw [cycleGraph_adj_successor (by have := hc.three_le_length; omega)]
  constructor
  · intro hij
    have hs := hi (C.mem_verts_toSubgraph.mpr (C.getVert_mem_support _))
      (C.mem_verts_toSubgraph.mpr (C.getVert_mem_support _)) hij
    obtain ⟨k, hk, hkl⟩ := C.toSubgraph_adj_iff.mp hs
    let l : Fin C.length := ⟨k, hkl⟩
    have hnext := cycle_getVert_successor C hc l
    change C.getVert (l + 1).val = C.getVert (k + 1) at hnext
    rw [← hnext, Sym2.eq_iff] at hk
    rcases hk with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have eli : l = i := cycle_getVert_injective C hc hl
      have elj : l + 1 = j := cycle_getVert_injective C hc hr
      exact Or.inl (elj.symm.trans (congrArg (fun z => z + 1) eli))
    · have elj : l = j := cycle_getVert_injective C hc hl
      have eli : l + 1 = i := cycle_getVert_injective C hc hr
      exact Or.inr (eli.symm.trans (congrArg (fun z => z + 1) elj))
  · rintro (rfl | rfl)
    · rw [cycle_getVert_successor C hc]
      exact C.adj_getVert_succ i.isLt
    · rw [cycle_getVert_successor C hc]
      exact (C.adj_getVert_succ j.isLt).symm

/-- A whole induced odd cycle and a universal additional hub form a literal odd wheel. -/
theorem odd_wheel_of_universal_hub {V : Type*} [Fintype V]
    (G : SimpleGraph V) {a : V} (C : G.Walk a a)
    (hc : C.IsCycle) (hi : C.toSubgraph.IsInduced) (hodd : Odd C.length)
    (hub : V) (hout : hub ∉ C.support)
    (hwhole : ∀ x : V, x = hub ∨ x ∈ C.support)
    (huniv : ∀ x ∈ C.support, G.Adj hub x) : is_odd_wheel G := by
  refine ⟨C.length, hc.three_le_length, hodd, hub,
    (fun i => C.getVert i.val), cycle_getVert_injective C hc, ?_, ?_, ?_⟩
  · intro i he
    exact hout (he ▸ C.getVert_mem_support i.val)
  · intro x
    rcases hwhole x with hx | hx
    · exact Or.inl hx
    · exact Or.inr ((cycle_mem_support_iff_getVert C hc x).mp hx)
  · intro x y
    constructor
    · intro hxy
      rcases hwhole x with rfl | hx
      · refine Or.inl ⟨rfl, ?_⟩
        rcases hwhole y with rfl | hy
        · exact (G.irrefl hxy).elim
        · exact (cycle_mem_support_iff_getVert C hc y).mp hy
      · rcases hwhole y with rfl | hy
        · exact Or.inr (Or.inl ⟨rfl, (cycle_mem_support_iff_getVert C hc x).mp hx⟩)
        · obtain ⟨i, rfl⟩ := (cycle_mem_support_iff_getVert C hc x).mp hx
          obtain ⟨j, rfl⟩ := (cycle_mem_support_iff_getVert C hc y).mp hy
          exact Or.inr (Or.inr ⟨i, j, rfl, rfl,
            (induced_cycle_getVert_adj_iff C hc hi i j).mp hxy⟩)
    · rintro (⟨rfl, j, rfl⟩ | ⟨rfl, i, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩)
      · exact huniv _ (C.getVert_mem_support _)
      · exact (huniv _ (C.getVert_mem_support _)).symm
      · exact (induced_cycle_getVert_adj_iff C hc hi i j).mpr hij

end TPerfect.Internal
end
