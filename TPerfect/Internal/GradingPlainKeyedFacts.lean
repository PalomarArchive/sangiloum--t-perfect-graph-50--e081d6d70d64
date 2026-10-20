module
public import TPerfect.GradingKeyed
public import TPerfect.GradingBZero

@[expose] public section
namespace TPerfect

theorem plain_or_keyed {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    is_plain G B C q hs z ∨ is_keyed G B C q hs z :=
  Classical.em _

theorem is_plain_iff_mem_gradingBZero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (t : {t : ℕ // 6 ≤ t ∧ t ≤ maxInternalDepth G C q hs.2.2.2})
    (ht : t.val = internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩) :
    is_plain G B C q hs z ↔
      ∀ b ∈ B, G.Adj b z.val → b ∈ gradingBZero G B C q hs t := by
  constructor
  · intro hp b hb hbz
    refine ⟨hb, ?_⟩
    simpa only [ht] using hp b hb hbz
  · intro hp b hb hbz
    have hv := (hp b hb hbz).2
    simpa only [ht] using hv

theorem is_keyed_iff_exists {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    is_keyed G B C q hs z ↔
      ∃ b ∈ B, G.Adj b z.val ∧ ∃ v : ↥(C ∪ {q}),
        internalDepth G C q hs.2.2.2 v ≤
          internalDepth G C q hs.2.2.2 ⟨z.val, Or.inl z.property.1⟩ - 3 ∧
        G.Adj b v.val := by
  classical
  simp only [is_keyed, is_plain, not_forall, exists_prop, not_not]

end TPerfect
end
