module
public import TPerfect.Internal.MinimalConnectorOffCycleBranch
import Mathlib.Data.Finset.Card

/-! Cycle size in a minimal induced connector is bounded by its terminal count. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- Every cycle in an inclusion-minimal connected terminal carrier has at most
as many vertices as there are terminals. -/
theorem minimal_connector_cycle_length_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hc : G.Connected)
    (hmin : Minimal (fun U : Finset V => S ⊆ U ∧
      (G.induce (U : Set V)).Connected) Finset.univ)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) :
    C.length ≤ S.card := by
  classical
  let A := C.support.toFinset
  have hchoose : ∀ v : A, ∃ t : S,
      ∀ (w : V), w ∈ C.support → (hwv : w ≠ v.val) → (htv : t.val ≠ v.val) →
        ¬ (G.induce {x | x ≠ v.val}).Reachable ⟨t.val, htv⟩ ⟨w, hwv⟩ := by
    intro v
    have hvC : v.val ∈ C.support := List.mem_toFinset.mp v.property
    by_cases hvS : v.val ∈ S
    · refine ⟨⟨v.val, hvS⟩, ?_⟩
      intro w hw hwv htv
      exact (htv rfl).elim
    · obtain ⟨t, ht, htv, hbranch⟩ :=
        minimal_connector_off_cycle_branch G S hc hmin C hC v.val hvC hvS
      exact ⟨⟨t, ht⟩, fun w hw hwv _ => hbranch w hw hwv⟩
  choose f hf using hchoose
  have hinj : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    by_contra hvw
    have hvC : v.val ∈ C.support := List.mem_toFinset.mp v.property
    have hwC : w.val ∈ C.support := List.mem_toFinset.mp w.property
    have ht := hf v
    have hu := hf w
    rw [← he] at hu
    have htv : (f v).val ≠ v.val := by
      intro h
      have hh := hu v.val hvC hvw (by simpa only [h] using hvw)
      exact hh (by simpa only [h] using
        (show (G.induce {x | x ≠ w.val}).Reachable ⟨v.val, hvw⟩ ⟨v.val, hvw⟩ from .rfl))
    have htw : (f v).val ≠ w.val := by
      intro h
      have hh := ht w.val hwC (Ne.symm hvw) (by simpa only [h] using (Ne.symm hvw))
      exact hh (by simpa only [h] using
        (show (G.induce {x | x ≠ v.val}).Reachable
          ⟨w.val, Ne.symm hvw⟩ ⟨w.val, Ne.symm hvw⟩ from .rfl))
    obtain ⟨p, hp⟩ := hc.exists_isPath (f v).val v.val
    have hwp : w.val ∈ p.support := by
      by_contra hn
      have havoid : ∀ z ∈ p.support, z ≠ w.val := by
        intro z hz hez
        exact hn (hez ▸ hz)
      have pd := p.induce {z | z ≠ w.val} havoid
      exact hu v.val hvC hvw htw pd.reachable
    have havoid : ∀ z ∈ (p.takeUntil w.val hwp).support, z ≠ v.val := by
      intro z hz hez
      exact Walk.endpoint_notMem_support_takeUntil hp hwp hvw (hez ▸ hz)
    have pd := (p.takeUntil w.val hwp).induce {z | z ≠ v.val} havoid
    exact ht w.val hwC (Ne.symm hvw) htv pd.reachable
  have hcard : A.card ≤ S.card := Finset.card_le_card_of_injective hinj
  have hset : C.support.toFinset = C.support.tail.toFinset := by
    rw [← C.cons_tail_support, List.toFinset_cons]
    exact Finset.insert_eq_of_mem
      (List.mem_toFinset.mpr (C.end_mem_tail_support hC.not_nil))
  have hlen : A.card = C.length := by
    rw [show A = C.support.tail.toFinset from hset, List.toFinset_card_of_nodup hC.support_nodup]
    simp only [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  exact hlen ▸ hcard

end TPerfect.Internal
end
