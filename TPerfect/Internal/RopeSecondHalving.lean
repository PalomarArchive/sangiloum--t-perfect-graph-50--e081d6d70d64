/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.Internal.GeneralComponentChoice
public import TPerfect.Internal.RopeHighLevel
public import TPerfect.Internal.OddGirthInduce
public import TPerfect.Internal.NestedInduceChromatic

/-! The component and level selections in the second halving of the rope
construction, from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Choose a chromatic component of `G[X]`, a high level in that component,
and a component of that level requiring at least twelve colours. -/
theorem rope_second_halving {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V)
    (ho : TPerfect.OddGirthAtLeast G 15)
    (hχ : 23 ≤ (G.induce X).chromaticNumber.toNat) :
    ∃ Y : Set V, Y ⊆ X ∧
      (∃ CY : (G.induce X).ConnectedComponent,
        Subtype.val '' CY.supp = Y) ∧
      (G.induce Y).Connected ∧
      (G.induce Y).chromaticNumber = (G.induce X).chromaticNumber ∧
      ∃ o : Y,
        let L : ℕ → Set V := fun i =>
          Subtype.val '' {v : Y | (G.induce Y).dist o v = i}
        ∃ j s : ℕ, 7 ≤ j ∧ s = j - 1 ∧ 6 ≤ s ∧
          12 ≤ (G.induce (L j)).chromaticNumber.toNat ∧
          ∃ Cstar : Set V,
            (∃ D : (G.induce (L (s + 1))).ConnectedComponent,
              Subtype.val '' D.supp = Cstar) ∧
            12 ≤ (G.induce Cstar).chromaticNumber.toNat := by
  classical
  obtain ⟨CY, hCYχ⟩ := exists_component_chromaticNumber_eq (G.induce X) (by omega)
  let Y : Set V := Subtype.val '' CY.supp
  letI : Fintype Y := Subtype.fintype (Membership.mem Y)
  have hYX : Y ⊆ X := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  let f : CY.supp → Y := fun x =>
    ⟨x.val.val, Set.mem_image_of_mem Subtype.val x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : Y => z.val) h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : CY.toSimpleGraph ≃g G.induce Y :=
    { Equiv.ofBijective f hf with map_rel_iff' := by intro a b; rfl }
  have hcY : (G.induce Y).Connected := e.connected_iff.mp CY.connected_toSimpleGraph
  have hYχ : (G.induce Y).chromaticNumber = (G.induce X).chromaticNumber := by
    calc
      (G.induce Y).chromaticNumber = CY.toSimpleGraph.chromaticNumber :=
        (chromaticNumber_nested_induce G X CY.supp).symm
      _ = (G.induce X).chromaticNumber := hCYχ
  obtain ⟨o⟩ := hcY.nonempty
  let L : ℕ → Set V := fun i =>
    Subtype.val '' {v : Y | (G.induce Y).dist o v = i}
  have hYbound : 23 ≤ (G.induce Y).chromaticNumber.toNat := by
    rw [hYχ]
    exact hχ
  obtain ⟨s, hs, hsχ⟩ := rope_high_level (G.induce Y) hcY
    (oddGirthAtLeast_induce G Y 15 ho) hYbound o
  have hLχ : 12 ≤ (G.induce (L (s + 1))).chromaticNumber.toNat := by
    rw [chromaticNumber_nested_induce G Y] at hsχ
    exact hsχ
  obtain ⟨D, hDχ⟩ := exists_component_chromaticNumber_eq
    (G.induce (L (s + 1))) (by omega)
  refine ⟨Y, hYX, ⟨CY, rfl⟩, hcY, hYχ, o, s + 1, s,
    by omega, by omega, hs, hLχ, Subtype.val '' D.supp, ⟨D, rfl⟩, ?_⟩
  have hCχ : (G.induce (Subtype.val '' D.supp)).chromaticNumber =
      (G.induce (L (s + 1))).chromaticNumber := by
    calc
      (G.induce (Subtype.val '' D.supp)).chromaticNumber =
          D.toSimpleGraph.chromaticNumber :=
        (chromaticNumber_nested_induce G (L (s + 1)) D.supp).symm
      _ = (G.induce (L (s + 1))).chromaticNumber := hDχ
  rw [hCχ]
  exact hLχ

end TPerfect.Internal
end
