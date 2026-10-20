module
public import TPerfect.SameGradingBlockCharacterization
public import TPerfect.KeyWitness
import TPerfect.Internal.GradingBlocksFull

public section
namespace TPerfect

/-- Every grading block is stable, and any two of its vertices admit an ambient
 even walk of length at most four. -/
theorem grading_blocks {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (z w : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (hblock : same_grading_block G B C q hs L z w) :
    ¬ G.Adj z.val w.val ∧
      ∃ p : G.Walk z.val w.val, Even p.length ∧ p.length ≤ 4 :=
by exact TPerfect.Internal.grading_blocks G B C q hs L W z w hblock

end TPerfect
end
