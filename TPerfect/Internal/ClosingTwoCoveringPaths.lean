module

public import TPerfect.RopeSetting
public import TPerfect.GradingAllowedEdge
import TPerfect.Internal.ClosingPlainPlain
import TPerfect.Internal.ClosingKeyedKeyed
import TPerfect.Internal.ClosingMixedNear
import TPerfect.Internal.ClosingMixedFar
import TPerfect.Internal.ClosingLowerNeighbor
import TPerfect.Internal.MixedPlainKeyedClassification

/-! Closing Step 2, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The actual allowed edge supplies the two covering paths and the same
covering vertex's lower neighbour. Containment inputs are derived by Closing setup. -/
theorem closing_two_covering_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (hrope : is_rope_setting G X o s Cstar Bstar q1)
    (B C : Set V) (q : V) (hs : is_extension_setting G B C q)
    (hB : B ⊆ Bstar) (hCq : C ∪ {q} ⊆ Cstar)
    (L : GradingListing G C q hs.2.2.2)
    (W : GradingKeyWitnesses G B C q hs L)
    (P : GradingRoutePrefixes G B C q hs L)
    (u v : {z : V // z ∈ C ∧ 5 < G.edist q z})
    (he : gradingAllowedEdge G B C q hs L W P u v) :
    ∃ (b a2 : V) (BB : Finset V) (S1 S2 : G.Walk q b),
      b ∈ BB ∧
      (∀ z ∈ BB, z ∈ B ∧ (G.Adj z u.val ∨ G.Adj z v.val)) ∧
      BB.card ≤ 2 ∧
      S1.IsPath ∧ S1.toSubgraph.IsInduced ∧
      S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
      S1.length % 2 ≠ S2.length % 2 ∧
      (∀ z ∈ S1.support, z ∈ C ∪ {q} ∨ z ∈ BB) ∧
      (∀ z ∈ S2.support, z ∈ C ∪ {q} ∨ z ∈ BB) ∧
      a2 ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1} ∧
      G.Adj a2 b ∧
      (∀ z ∈ BB, z ≠ b → ¬ G.Adj a2 z) ∧
      (∀ z ∈ C ∪ {q}, ¬ G.Adj a2 z) := by
  classical
  let Result : Prop := ∃ (b a2 : V) (BB : Finset V) (S1 S2 : G.Walk q b),
      b ∈ BB ∧
      (∀ z ∈ BB, z ∈ B ∧ (G.Adj z u.val ∨ G.Adj z v.val)) ∧
      BB.card ≤ 2 ∧
      S1.IsPath ∧ S1.toSubgraph.IsInduced ∧ S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
      S1.length % 2 ≠ S2.length % 2 ∧
      (∀ z ∈ S1.support, z ∈ C ∪ {q} ∨ z ∈ BB) ∧
      (∀ z ∈ S2.support, z ∈ C ∪ {q} ∨ z ∈ BB) ∧
      a2 ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1} ∧
      G.Adj a2 b ∧ (∀ z ∈ BB, z ≠ b → ¬ G.Adj a2 z) ∧
      (∀ z ∈ C ∪ {q}, ¬ G.Adj a2 z)
  change Result
  have single (b : V) (hb : b ∈ B) (hbuv : G.Adj b u.val ∨ G.Adj b v.val)
      (S1 S2 : G.Walk q b)
      (hp : S1.IsPath ∧ S1.toSubgraph.IsInduced ∧ S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
        S1.length % 2 ≠ S2.length % 2 ∧
        (∀ z ∈ S1.support, z ∈ C ∪ {q} ∪ {b}) ∧
        (∀ z ∈ S2.support, z ∈ C ∪ {q} ∪ {b})) : Result := by
    obtain ⟨a2, ha2, hab, hanti⟩ := closing_lower_neighbor G X o s Cstar Bstar q1
      hrope B C q b hB hCq hb
    refine ⟨b, a2, {b}, S1, S2, by simp, ?_, by simp,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_, ?_, ha2, hab, ?_, hanti⟩
    · intro z hz
      have hz' : z = b := Finset.mem_singleton.mp hz
      exact hz' ▸ ⟨hb, hbuv⟩
    · intro z hz
      rcases hp.2.2.2.2.2.1 z hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (by simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using hz)
    · intro z hz
      rcases hp.2.2.2.2.2.2 z hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (by simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using hz)
    · intro z hz hne
      exact (hne (Finset.mem_singleton.mp hz)).elim
  have pair (b z : V) (hb : b ∈ B) (hz : z ∈ B)
      (hends : (G.Adj b v.val ∧ G.Adj z u.val) ∨ (G.Adj b u.val ∧ G.Adj z v.val))
      (S1 S2 : G.Walk q b)
      (hp : S1.IsPath ∧ S1.toSubgraph.IsInduced ∧ S2.IsPath ∧ S2.toSubgraph.IsInduced ∧
        S1.length % 2 ≠ S2.length % 2 ∧
        (∀ x ∈ S1.support, x ∈ C ∪ {q} ∪ {b, z}) ∧
        (∀ x ∈ S2.support, x ∈ C ∪ {q} ∪ {b, z})) : Result := by
    obtain ⟨a2, ha2, hab, hanti⟩ := closing_lower_neighbor G X o s Cstar Bstar q1
      hrope B C q b hB hCq hb
    have haz : ¬ G.Adj a2 z := by
      rcases hends with hends | hends
      · exact closing_lower_neighbor_avoids_other_cover G hs.1 a2 b z u.val v.val
          hab hends.1 hends.2 he.1
      · exact closing_lower_neighbor_avoids_other_cover G hs.1 a2 b z v.val u.val
          hab hends.1 hends.2 he.1.symm
    refine ⟨b, a2, {b, z}, S1, S2, by simp, ?_, Finset.card_insert_le _ _ |>.trans
      (by simp), hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      ?_, ?_, ha2, hab, ?_, hanti⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rcases hends with hh | hh
        · exact ⟨hb, Or.inr hh.1⟩
        · exact ⟨hb, Or.inl hh.1⟩
      · rcases hends with hh | hh
        · exact ⟨hz, Or.inl hh.2⟩
        · exact ⟨hz, Or.inr hh.2⟩
    · intro x hx
      rcases hp.2.2.2.2.2.1 x hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (by simpa using hx)
    · intro x hx
      rcases hp.2.2.2.2.2.2 x hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (by simpa using hx)
    · intro x hx hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (hne hx).elim
      · exact haz
  have mixed (x y : {z : V // z ∈ C ∧ 5 < G.edist q z})
      (hx : is_plain G B C q hs x) (hy : is_keyed G B C q hs y)
      (hexy : gradingAllowedEdge G B C q hs L W P x y)
      (hend : (x = u ∧ y = v) ∨ (x = v ∧ y = u)) : Result := by
    rcases (mixed_plain_keyed_classification G B C q hs L W P x y hx hy
      hexy.1 hexy.2).2.2 with hnear | hfar
    · obtain ⟨b, hb, hby, S1, S2, hp⟩ :=
        closing_mixed_near_paths G B C q hs L W P x y hx hy hexy hnear
      apply single b hb ?_ S1 S2 hp
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr hby
      · exact Or.inl hby
    · obtain ⟨b, z, hb, hz, _, hbx, hzy, S1, S2, hp⟩ :=
        closing_mixed_far_paths G B C q hs L W P x y hx hy hexy hfar
      apply pair b z hb hz ?_ S1 S2 hp
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hbx, hzy⟩
      · exact Or.inl ⟨hbx, hzy⟩
  by_cases hu : is_plain G B C q hs u
  · by_cases hv : is_plain G B C q hs v
    · obtain ⟨b, hb, hbv, S1, S2, hp⟩ :=
        closing_plain_plain_paths G B C q hs L W P u v hu hv he
      exact single b hb (Or.inr hbv) S1 S2 hp
    · exact mixed u v hu hv he (Or.inl ⟨rfl, rfl⟩)
  · by_cases hv : is_plain G B C q hs v
    · exact mixed v u hv hu ⟨he.1.symm, he.2.symm⟩ (Or.inr ⟨rfl, rfl⟩)
    · obtain ⟨b, z, hb, hz, _, hends, S1, S2, hp⟩ :=
        closing_keyed_keyed_paths G B C q hs L W P u v hu hv he
      exact pair b z hb hz hends S1 S2 hp

end TPerfect.Internal
end
