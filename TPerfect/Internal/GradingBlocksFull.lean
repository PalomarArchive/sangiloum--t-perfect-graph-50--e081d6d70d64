module
public import TPerfect.SameGradingBlockCharacterization
public import TPerfect.KeyWitness
import TPerfect.Internal.GradingBlockCore

public section
namespace TPerfect.Internal

/-- Any two far vertices in one grading block are nonadjacent and joined by an
ambient even walk of length at most four. -/
theorem grading_blocks {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (z w : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hblock : same_grading_block G B C q hs L z w) :
    ¬ G.Adj z.val w.val ∧
      ∃ p : G.Walk z.val w.val, Even p.length ∧ p.length ≤ 4 := by
  obtain hkeyed | hplain := (TPerfect.same_grading_block_iff G B C q hs L z w).mp hblock
  · obtain ⟨hz, hw, hindex⟩ := hkeyed
    have hkey : keyVertex G B C q hs L w hw = keyVertex G B C q hs L z hz := by
      apply (key_vertex_characterization G B C q hs L w hw _).mpr
      exact ⟨keyIndex G B C q hs L z hz,
        (key_index_characterization G B C q hs L w hw _).mp hindex.symm, rfl⟩
    let bw : V := keyWitness G B C q hs L W w hw
    have hmw : G.Adj (keyVertex G B C q hs L w hw).val bw :=
      (W w hw).property.2.2
    rw [hkey] at hmw
    obtain ⟨hwalk, hnonadj⟩ := exists_even_walk_le_four_and_not_adj_of_common_key hs.1
      (W z hz).property.2.1 (W z hz).property.2.2 (W w hw).property.2.1 hmw
    exact ⟨hnonadj, hwalk⟩
  · obtain ⟨hz, hw, _hdepth, hindex⟩ := hplain
    have hmz := ((parent_index_characterization G B C q hs L z hz _).mp rfl).1
    have hmw := ((parent_index_characterization G B C q hs L w hw _).mp hindex.symm).1
    obtain ⟨⟨p, heven, hlength⟩, hnonadj⟩ :=
      exists_even_walk_le_two_and_not_adj_of_common_parent hs.1 hmz hmw
    exact ⟨hnonadj, p, heven, hlength.trans (by decide)⟩

end TPerfect.Internal
end
