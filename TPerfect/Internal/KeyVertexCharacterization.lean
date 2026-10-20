module
public import TPerfect.KeyVertex
public import TPerfect.KeyIndexCharacterization

public section
namespace TPerfect.Internal

theorem key_vertex_characterization {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hk : is_keyed G B C q hs z)
    (v : ↥(C ∪ {q})) :
    keyVertex G B C q hs L z hk = v ↔
      ∃ i : Fin L.length, ((∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration i).val.val b) ∧
      ∀ j : Fin L.length,
        (∃ b ∈ B, G.Adj b z.val ∧ G.Adj (L.enumeration j).val.val b) → i ≤ j) ∧
        (L.enumeration i).val = v := by
  constructor
  · intro hv
    exact ⟨keyIndex G B C q hs L z hk,
      (TPerfect.key_index_characterization G B C q hs L z hk _).mp rfl, hv⟩
  · rintro ⟨i, hi, hv⟩
    have he := (TPerfect.key_index_characterization G B C q hs L z hk i).mpr hi
    simpa only [keyVertex, he] using hv

end TPerfect.Internal
end
