/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.CoreSphereTransfer
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Chromatic numbers of component distance levels and ambient spheres,
from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Viewing a component distance level as its ambient sphere preserves its
induced chromatic number. -/
theorem core_level_chromatic_eq_ambient {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) (v : C) (t : ℕ) :
    (C.toSimpleGraph.induce {x : C | C.toSimpleGraph.dist v x = t}).chromaticNumber =
      (G.induce {x : V | G.edist v.val x = (t : ℕ∞)}).chromaticNumber := by
  classical
  let L : Set C := {x : C | C.toSimpleGraph.dist v x = t}
  let S : Set V := {x : V | G.edist v.val x = (t : ℕ∞)}
  have hs : Subtype.val '' L = S := core_component_level_image_eq_edist_sphere G C v t
  let f : L → S := fun x => ⟨x.val.val, hs ▸ Set.mem_image_of_mem Subtype.val x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) h))
    · intro y
      have hy : y.val ∈ Subtype.val '' L := hs.symm ▸ y.property
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : C.toSimpleGraph.induce L ≃g G.induce S :=
    { Equiv.ofBijective f hf with map_rel_iff' := by intro a b; rfl }
  exact le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom e.toHom)
    (SimpleGraph.chromaticNumber_mono_of_hom e.symm.toHom)

end TPerfect.Internal
end
