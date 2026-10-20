module
public import TPerfect.KeyedRoutePrefix
public import TPerfect.KeyWitness

@[expose] public section
namespace TPerfect

/-- The route formed from the fixed prefix and keyed-witness choices. -/
noncomputable def gradingRoute {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : G.Walk q z.val := by
  classical
  exact if hp : is_plain G B C q hs z then
    ((P.1 z hp).val.map (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).concat
      (by
        obtain ⟨i, hi, he⟩ :=
          (parent_vertex_characterization G B C q hs L z hp _).mp rfl
        exact he ▸ hi.1)
  else
    (((keyedRoutePrefix G B C q hs L P z hp).map
      (SimpleGraph.Embedding.induce (C ∪ {q})).toHom).concat
        (W z hp).property.2.2).concat (W z hp).property.2.1

end TPerfect
end
