/- Copyright (c) 2026. All rights reserved. -/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! A component retaining the chromatic number of a finite graph with positive
chromatic number. This conditional internal helper supports the component
selections in the source manuscript. -/

public section

namespace TPerfect.Internal

/-- A finite graph with positive chromatic number has a connected component
with the same chromatic number. -/
theorem exists_component_chromaticNumber_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hχ : 0 < H.chromaticNumber.toNat) :
    ∃ C : H.ConnectedComponent,
      C.toSimpleGraph.chromaticNumber = H.chromaticNumber := by
  classical
  have hV : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    simp only [H.chromaticNumber_eq_zero_of_isEmpty, ENat.toNat_zero,
      lt_self_iff_false] at hχ
  let : Nonempty V := hV
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨C, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun C : H.ConnectedComponent => C.toSimpleGraph.chromaticNumber)
    Finset.univ_nonempty
  refine ⟨C, le_antisymm
    (SimpleGraph.chromaticNumber_mono_of_hom C.toSimpleGraph_hom) ?_⟩
  apply SimpleGraph.chromaticNumber_le_of_forall_imp
  intro n hn
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro D
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  exact (hmax D (Finset.mem_univ D)).trans hn.chromaticNumber_le

end TPerfect.Internal
end
