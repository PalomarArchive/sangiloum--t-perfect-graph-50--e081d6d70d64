/- Copyright (c) 2026. All rights reserved. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Chromatic transport from a nested induced carrier to its ambient image,
as used in the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Inducing first on `W` and then on `S` preserves the chromatic number of
the graph induced on the ambient image of `S`. -/
theorem chromaticNumber_nested_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) (W : Set V) (S : Set W) :
    ((G.induce W).induce S).chromaticNumber =
      (G.induce (Subtype.val '' S)).chromaticNumber := by
  classical
  let f : S → Subtype.val '' S := fun x =>
    ⟨x.val.val, Set.mem_image_of_mem Subtype.val x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : Subtype.val '' S => z.val) h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : (G.induce W).induce S ≃g G.induce (Subtype.val '' S) :=
    { Equiv.ofBijective f hf with map_rel_iff' := by intro a b; rfl }
  exact le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)

end TPerfect.Internal
end
