module
public import TPerfect.GradingRoutePrefixes

/-! Availability of the fixed shortest prefixes in the source route definition. -/

public section
namespace TPerfect.Internal

/-- Internal connectedness supplies every source-permitted shortest prefix. -/
theorem nonempty_grading_route_prefixes {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2) :
    Nonempty (GradingRoutePrefixes G B C q hs L) := by
  classical
  have hex : ∀ v : ↥(C ∪ {q}), Nonempty
      {p : (G.induce (C ∪ {q})).Walk
        ⟨q, Or.inr (Set.mem_singleton q)⟩ v //
        p.IsPath ∧ p.length = internalDepth G C q hs.2.2.2 v} := by
    intro v
    obtain ⟨p, hp, hlen⟩ := hs.2.2.2.exists_path_of_dist
      ⟨q, Or.inr (Set.mem_singleton q)⟩ v
    exact ⟨⟨p, hp, hlen⟩⟩
  exact ⟨⟨fun z hp => Classical.choice (hex (parentVertex G B C q hs L z hp)),
    fun z hk => Classical.choice (hex (keyVertex G B C q hs L z hk))⟩⟩

end TPerfect.Internal
end
