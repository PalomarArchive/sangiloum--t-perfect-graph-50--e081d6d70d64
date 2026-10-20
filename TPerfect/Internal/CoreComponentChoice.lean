/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.OddGirthAtLeast

/-! Choosing a component retaining the chromatic number and odd girth,
from the source manuscript. -/

public section
open scoped Classical

namespace TPerfect.Internal

-- The source chooses a root vertex even though the certificates concern its component.
set_option linter.unusedVariables false in
/-- A graph in the core proposition has a connected component with the same
chromatic number, the same odd-girth bound, and a vertex to serve as root. -/
theorem core_component_choice {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hodd : OddGirthAtLeast G 15)
    (hchi : 45 ≤ G.chromaticNumber.toNat) :
    ∃ C : G.ConnectedComponent, ∃ v : C,
      C.toSimpleGraph.Connected ∧
      C.toSimpleGraph.chromaticNumber = G.chromaticNumber ∧
      45 ≤ C.toSimpleGraph.chromaticNumber.toNat ∧
      OddGirthAtLeast C.toSimpleGraph 15 := by
  classical
  have hV : Nonempty V := by
    by_contra h
    haveI : IsEmpty V := not_nonempty_iff.mp h
    simp only [G.chromaticNumber_eq_zero_of_isEmpty, ENat.toNat_zero,
      Nat.reduceLeDiff] at hchi
  letI : Nonempty V := hV
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨C, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun C : G.ConnectedComponent => C.toSimpleGraph.chromaticNumber)
    Finset.univ_nonempty
  have heq : C.toSimpleGraph.chromaticNumber = G.chromaticNumber := by
    apply le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom C.toSimpleGraph_hom)
    apply SimpleGraph.chromaticNumber_le_of_forall_imp
    intro n hn
    apply SimpleGraph.colorable_iff_forall_connectedComponents.mpr
    intro D
    apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    exact (hmax D (Finset.mem_univ D)).trans hn.chromaticNumber_le
  obtain ⟨v⟩ := C.connected_toSimpleGraph.nonempty
  refine ⟨C, v, C.connected_toSimpleGraph, heq, heq ▸ hchi, ?_⟩
  intro w c hc hcOdd
  have hcMap : (c.map C.toSimpleGraph_hom).IsCycle :=
    hc.map Subtype.val_injective
  have hcMapOdd : Odd (c.map C.toSimpleGraph_hom).length := by
    simpa only [SimpleGraph.Walk.length_map] using hcOdd
  simpa only [SimpleGraph.Walk.length_map] using hodd _ _ hcMap hcMapOdd

end TPerfect.Internal
end
