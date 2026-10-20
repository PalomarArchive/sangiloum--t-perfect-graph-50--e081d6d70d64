module
public import TPerfect.GradingKeyWitnesses
import TPerfect.Internal.GradingParentKeyFacts

public section
namespace TPerfect

theorem nonempty_grading_key_witnesses {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2) :
    Nonempty (GradingKeyWitnesses G B C q hs L) := by
  classical
  have hfinite : ∀ s : Finset V,
      Nonempty ((z : {z : V // z ∈ C ∧ 5 < G.edist q z}) →
        (hk : is_keyed G B C q hs z) → z.val ∈ s →
          {b : V // b ∈ B ∧ G.Adj b z.val ∧
            G.Adj (keyVertex G B C q hs L z hk).val b}) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨fun z _ hz => False.elim (Finset.notMem_empty z.val hz)⟩
    | @insert a s _ ih =>
        obtain ⟨ws⟩ := ih
        by_cases ha : a ∈ C ∧ 5 < G.edist q a
        · by_cases hka : is_keyed G B C q hs ⟨a, ha⟩
          · obtain ⟨b, hb, hbz, hkb⟩ := key_witness_exists G B C q hs L ⟨a, ha⟩ hka
            refine ⟨fun z hk hz => ?_⟩
            by_cases hza : z.val = a
            · have hzeq : z = ⟨a, ha⟩ := Subtype.ext hza
              subst z
              exact ⟨b, hb, hbz, hkb⟩
            · exact ws z hk (Finset.mem_of_mem_insert_of_ne hz hza)
          · refine ⟨fun z hk hz => ?_⟩
            have hza : z.val ≠ a := by
              intro heq
              have hzeq : z = ⟨a, ha⟩ := Subtype.ext heq
              subst z
              exact hka hk
            exact ws z hk (Finset.mem_of_mem_insert_of_ne hz hza)
        · refine ⟨fun z hk hz => ?_⟩
          have hza : z.val ≠ a := by
            intro heq
            apply ha
            exact heq ▸ z.property
          exact ws z hk (Finset.mem_of_mem_insert_of_ne hz hza)
  obtain ⟨w⟩ := hfinite Finset.univ
  exact ⟨fun z hk => w z hk (Finset.mem_univ z.val)⟩

end TPerfect
end
