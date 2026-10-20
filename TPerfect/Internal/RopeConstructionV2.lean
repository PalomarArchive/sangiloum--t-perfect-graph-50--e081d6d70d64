module

public import TPerfect.OddGirthAtLeast
public import TPerfect.QuasiFiveArithmeticRopeV2
import TPerfect.Internal.RopeFourStagesOrderedV2
import TPerfect.Internal.ClosingOrderedConstructionV2

/-! Proposition rope with actual cyclic traversal, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- The four dependent extensions and closing paths produce the ordered rope in X. -/
theorem rope_construction_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V)
    (ho : OddGirthAtLeast G 15)
    (hχ : 23 ≤ (G.induce X).chromaticNumber.toNat) :
    ∃ (q : Fin 5 → V)
      (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))),
      is_quasi_five_arithmetic_rope_v2 G X q Q := by
  obtain ⟨Y, hYX, o, s, Cstar, Bstar, q1, q, Q, B, C,
      hpartial, _, _, heven2, heven4, hpotential, hordered⟩ :=
    rope_four_stages_ordered_from_chromatic_v2 G X ho hχ
  obtain ⟨R, _, _, _, hrope⟩ :=
    closing_ordered_construction_v2 G Y o s Cstar Bstar q1 q Q B C
      hpartial heven2 heven4 hpotential (fun choice =>
        ⟨(hordered choice).1, (hordered choice).2.1⟩)
  let Qcycle : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1)) :=
    Fin.lastCases
      (fun h => (R h).copy rfl rfl)
      (fun i h => (Q i h).copy rfl (by congr 1; fin_cases i <;> rfl))
  change is_quasi_five_arithmetic_rope_v2 G Y q Qcycle at hrope
  obtain ⟨hpath, hsupport, hodd, heven, hcycle, hdist⟩ := hrope
  exact ⟨q, Qcycle, hpath, fun i h v hv => hYX (hsupport i h v hv),
    hodd, heven, hcycle, hdist⟩

end TPerfect.Internal
end
