/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.OddGirthAtLeast

/-! Odd-girth bounds pass to induced subgraphs, as used in
the source manuscript. -/

public section
open scoped Classical

namespace TPerfect.Internal

/-- Every odd cycle in an induced subgraph maps to an odd cycle of the same
length in the ambient graph. -/
theorem oddGirthAtLeast_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (n : ℕ)
    (h : TPerfect.OddGirthAtLeast G n) :
    TPerfect.OddGirthAtLeast (G.induce X) n := by
  intro v c hc ho
  have hm : (c.map (SimpleGraph.Embedding.induce X).toHom).IsCycle :=
    hc.map Subtype.val_injective
  have hodd : Odd (c.map (SimpleGraph.Embedding.induce X).toHom).length := by
    simpa only [SimpleGraph.Walk.length_map] using ho
  simpa only [SimpleGraph.Walk.length_map] using h _ _ hm hodd

end TPerfect.Internal
end
