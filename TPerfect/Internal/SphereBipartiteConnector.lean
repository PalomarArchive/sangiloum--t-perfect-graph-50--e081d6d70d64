module
public import TPerfect.OddGirthAtLeast
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TPerfect.Internal.OddClosedWalk
import TPerfect.Internal.OddGirthInduce
import TPerfect.Internal.MinimalConnectorCycleCard

/-! A small terminal set in odd girth at least seven has an induced bipartite connector. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- A connected graph of odd girth at least seven has an induced connected
bipartite subgraph containing any stable set of at most five terminals. -/
theorem sphere_bipartite_connector {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (hc : G.Connected)
    (ho : OddGirthAtLeast G 7) (_hs : G.IsIndepSet (S : Set V))
    (hn : S.card ≤ 5) :
    ∃ T : Set V, (S : Set V) ⊆ T ∧ (G.induce T).Connected ∧
      (G.induce T).IsBipartite := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : Finset V, Minimal (fun W : Finset V =>
      S ⊆ W ∧ (G.induce (W : Set V)).Connected) U := by
    apply exists_minimal_of_wellFoundedLT
    refine ⟨Finset.univ, Finset.subset_univ S, ?_⟩
    rw [show (↑(Finset.univ : Finset V) : Set V) = Set.univ from Finset.coe_univ]
    exact hc.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
  let H := G.induce (U : Set V)
  let R : Finset (U : Set V) := Finset.univ.filter (fun x => x.val ∈ S)
  have hcH : H.Connected := hU.1.2
  have hminH : Minimal (fun A : Finset (U : Set V) => R ⊆ A ∧
      (H.induce (A : Set (U : Set V))).Connected) Finset.univ := by
    constructor
    · refine ⟨Finset.subset_univ R, ?_⟩
      rw [show (↑(Finset.univ : Finset (U : Set V)) : Set (U : Set V)) = Set.univ
        from Finset.coe_univ]
      exact hcH.map H.induceUnivIso.symm.toHom H.induceUnivIso.symm.surjective
    · intro A hA _
      let W : Finset V := A.image Subtype.val
      have hWU : W ⊆ U := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact y.property
      have hSW : S ⊆ W := by
        intro x hx
        let y : (U : Set V) := ⟨x, hU.1.1 hx⟩
        have hy : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hx⟩
        exact Finset.mem_image.mpr ⟨y, hA.1 hy, rfl⟩
      let f : H.induce (A : Set (U : Set V)) →g G.induce (W : Set V) :=
        ⟨fun x => ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩,
          fun h => h⟩
      have hf : Function.Surjective f := by
        rintro ⟨x, hx⟩
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
        exact ⟨⟨y, hy⟩, Subtype.ext he⟩
      have hconnW : (G.induce (W : Set V)).Connected := hA.2.map f hf
      have hback : U ⊆ W := hU.2 ⟨hSW, hconnW⟩ hWU
      intro x _
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (hback x.property)
      have hyx : y = x := Subtype.ext he
      exact hyx ▸ hy
  have hcard : R.card ≤ S.card := by
    let f : R → S := fun x => ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩
    apply Finset.card_le_card_of_injective (f := f)
    intro x y h
    have he : x.val.val = y.val.val := congrArg (fun z : S => z.val) h
    exact Subtype.ext (Subtype.ext he)
  have hoH : OddGirthAtLeast H 7 := oddGirthAtLeast_induce G (U : Set V) 7 ho
  refine ⟨(U : Set V), hU.1.1, hcH, ?_⟩
  apply two_colorable_iff_forall_loop_even.mpr
  intro a p
  apply Nat.not_odd_iff_even.mp
  intro hp
  obtain ⟨b, C, hC, hodd, _, _⟩ :=
    exists_odd_cycle_le_with_edges_subset_of_odd_closed_walk H p hp
  have hlow := hoH b C hC hodd
  have hupp := minimal_connector_cycle_length_le_card H R hcH hminH C hC
  omega

end TPerfect.Internal
end
