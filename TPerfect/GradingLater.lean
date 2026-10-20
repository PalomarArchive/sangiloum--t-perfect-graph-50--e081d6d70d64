/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.GradingEarlier
public import TPerfect.KeyDepth
import TPerfect.Internal.GradingLaterFull

public section
namespace TPerfect

/-- Later vertices avoid the earlier listed vertices and their covering neighbours. -/
theorem grading_later_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    ((hp : is_plain G B C q hs z) →
      ∀ w : {w : V // w ∈ C ∧ 5 < G.edist q w},
        grading_earlier G B C q hs L z w →
        internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ ≤
          internalDepth G C q hs.2.2.2 ⟨w.val, Or.inl w.property.1⟩ ∧
        (∀ i : Fin L.length, i ≤ parentIndex G B C q hs L z hp →
          ¬ G.Adj (L.enumeration i).val.val w.val) ∧
        (∀ b ∈ B, G.Adj b w.val → ∀ v : ↥(C ∪ {q}),
          internalDepth G C q hs.2.2.2 v ≤
            internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 3 →
          ¬ G.Adj b v.val)) ∧
    ((hk : is_keyed G B C q hs z) →
      ∀ w : {w : V // w ∈ C ∧ 5 < G.edist q w},
        grading_earlier G B C q hs L z w →
        keyDepth G B C q hs L z hk + 3 ≤
          internalDepth G C q hs.2.2.2 ⟨w.val, Or.inl w.property.1⟩ ∧
        (∀ i : Fin L.length, i ≤ keyIndex G B C q hs L z hk →
          ¬ G.Adj (L.enumeration i).val.val w.val) ∧
        (∀ b ∈ B, G.Adj b w.val → ∀ i : Fin L.length,
          i ≤ keyIndex G B C q hs L z hk →
          ¬ G.Adj b (L.enumeration i).val.val)) :=
by exact TPerfect.Internal.grading_later_vertices_full G B C q hs L z

end TPerfect
end
