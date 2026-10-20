module

public import TPerfect.TContraction
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! Canonical quotient classes and edges for the t-contraction operation in
the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

/-- The collapsed class consists exactly of the closed neighborhood. -/
theorem closed_star_mk_eq_hub_iff {V : Type*} (G : SimpleGraph V) (v x : V) :
    Quotient.mk (closedStarSetoid G v) x = Quotient.mk (closedStarSetoid G v) v ↔
      x = v ∨ G.Adj v x := by
  rw [Quotient.eq]
  change (x = v ∨ ((x = v ∨ G.Adj v x) ∧ (v = v ∨ G.Adj v v))) ↔ _
  simp only [true_or, and_true, or_self_left]

/-- Every vertex outside the closed neighborhood is its own quotient class. -/
theorem closed_star_mk_eq_outside_iff {V : Type*} (G : SimpleGraph V)
    (v x : V) (hxv : x ≠ v) (hvx : ¬ G.Adj v x) (a : V) :
    Quotient.mk (closedStarSetoid G v) a = Quotient.mk (closedStarSetoid G v) x ↔
      a = x := by
  rw [Quotient.eq]
  change (a = x ∨ ((a = v ∨ G.Adj v a) ∧ (x = v ∨ G.Adj v x))) ↔ _
  exact ⟨fun h => h.elim id (fun h => (h.2.elim hxv hvx).elim), Or.inl⟩

/-- Contraction does not change adjacency between two outside vertices. -/
theorem tContraction_adj_outside_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (x y : V) (hxv : x ≠ v) (hvx : ¬ G.Adj v x)
    (hyv : y ≠ v) (hvy : ¬ G.Adj v y) :
    (tContraction G v hs).Adj (Quotient.mk _ x) (Quotient.mk _ y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨_, a, b, ha, hb, hab⟩
    have ea := (closed_star_mk_eq_outside_iff G v x hxv hvx a).mp ha
    have eb := (closed_star_mk_eq_outside_iff G v y hyv hvy b).mp hb
    simpa only [ea, eb] using hab
  · intro hxy
    refine ⟨?_, x, y, rfl, rfl, hxy⟩
    intro hq
    exact G.ne_of_adj hxy ((closed_star_mk_eq_outside_iff G v y hyv hvy x).mp hq)

/-- A hub-to-outside edge is witnessed by an original neighbor of the center. -/
theorem tContraction_adj_hub_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (x : V) (hxv : x ≠ v) (hvx : ¬ G.Adj v x) :
    (tContraction G v hs).Adj (Quotient.mk _ v) (Quotient.mk _ x) ↔
      ∃ a : V, G.Adj v a ∧ G.Adj a x := by
  constructor
  · rintro ⟨_, a, b, ha, hb, hab⟩
    have eb := (closed_star_mk_eq_outside_iff G v x hxv hvx b).mp hb
    have hax : G.Adj a x := eb ▸ hab
    rcases (closed_star_mk_eq_hub_iff G v a).mp ha with rfl | hva
    · exact (hvx hax).elim
    · exact ⟨a, hva, hax⟩
  · rintro ⟨a, hva, hax⟩
    refine ⟨?_, a, x, (closed_star_mk_eq_hub_iff G v a).mpr (Or.inr hva), rfl, hax⟩
    intro hq
    exact hxv ((closed_star_mk_eq_outside_iff G v x hxv hvx v).mp hq).symm

/-- After deleting the center, quotient projection preserves every edge.
Stability of the open neighborhood prevents adjacent vertices from collapsing. -/
@[expose] def tContractionDeleteHom {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v)) :
    G.induce {x | x ≠ v} →g tContraction G v hs where
  toFun x := Quotient.mk (closedStarSetoid G v) x.val
  map_rel' := by
    intro x y hxy
    refine ⟨?_, x.val, y.val, rfl, rfl, hxy⟩
    intro hq
    have hr : x.val = y.val ∨
        ((x.val = v ∨ G.Adj v x.val) ∧ (y.val = v ∨ G.Adj v y.val)) :=
      Quotient.exact hq
    rcases hr with he | ⟨hx, hy⟩
    · exact G.ne_of_adj hxy he
    · exact hs (hx.resolve_left x.property) (hy.resolve_left y.property)
        (G.ne_of_adj hxy) hxy

/-- The canonical homomorphism is literally quotient projection. -/
@[simp] theorem tContractionDeleteHom_apply {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (x : {x : V | x ≠ v}) :
    tContractionDeleteHom G v hs x = Quotient.mk (closedStarSetoid G v) x.val := rfl

end TPerfect.Internal
end
