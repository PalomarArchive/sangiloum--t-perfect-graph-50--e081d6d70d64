module

public import TPerfect.QuasiFiveArithmeticRope

/-! Choosing three odd cyclic arcs from the parity clauses of a quasi-five rope.
See the source manuscript and the observation following NW26 Proposition 2.2. -/

public section
namespace TPerfect.Internal
open scoped BigOperators

/-- One choice of the five alternatives makes all three arcs between ordered
anchor indices odd. -/
theorem rope_three_arc_parity
    (len : Fin 5 → Fin 2 → ℕ)
    (hodd : ∀ i, Odd (len i 0))
    (heven : ∀ i, Even (len i 1) ∨ Even (len (i + 1) 1))
    (i j k : Fin 5) (hij : i.val < j.val) (hjk : j.val < k.val) :
    ∃ choice : Fin 5 → Fin 2,
      Odd (∑ t ∈ Finset.univ.filter (fun t : Fin 5 => i.val ≤ t.val ∧ t.val < j.val),
        len t (choice t)) ∧
      Odd (∑ t ∈ Finset.univ.filter (fun t : Fin 5 => j.val ≤ t.val ∧ t.val < k.val),
        len t (choice t)) ∧
      Odd (∑ t ∈ Finset.univ.filter (fun t : Fin 5 => k.val ≤ t.val ∨ t.val < i.val),
        len t (choice t)) := by
  have hp (a : Fin 5) : ∃ x y : Fin 2, Odd (len a x + len (a + 1) y) := by
    rcases heven a with ha | ha
    · exact ⟨1, 0, ha.add_odd (hodd (a + 1))⟩
    · exact ⟨0, 1, (hodd a).add_even ha⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all only [Nat.reduceLT]
  · -- Anchors 0, 1, 2.
    refine ⟨![0, 0, 0, 0, 0], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨hodd 0, hodd 1, (hodd 2).add_even ((hodd 3).add_odd (hodd 4))⟩
  · -- Anchors 0, 1, 3.
    obtain ⟨x0, y0, h0⟩ := hp 1
    obtain ⟨x1, y1, h1⟩ := hp 3
    refine ⟨![0, x0, y0, x1, y1], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨hodd 0, h0, h1⟩
  · -- Anchors 0, 1, 4.
    refine ⟨![0, 0, 0, 0, 0], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨hodd 0, (hodd 1).add_even ((hodd 2).add_odd (hodd 3)), hodd 4⟩
  · -- Anchors 0, 2, 3.
    obtain ⟨x0, y0, h0⟩ := hp 0
    obtain ⟨x1, y1, h1⟩ := hp 3
    refine ⟨![x0, y0, 0, x1, y1], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨h0, hodd 2, h1⟩
  · -- Anchors 0, 2, 4.
    obtain ⟨x0, y0, h0⟩ := hp 0
    obtain ⟨x1, y1, h1⟩ := hp 2
    refine ⟨![x0, y0, x1, y1, 0], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨h0, h1, hodd 4⟩
  · -- Anchors 0, 3, 4.
    refine ⟨![0, 0, 0, 0, 0], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨(hodd 0).add_even ((hodd 1).add_odd (hodd 2)), hodd 3, hodd 4⟩
  · -- Anchors 1, 2, 3.
    refine ⟨![0, 0, 0, 0, 0], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨hodd 1, hodd 2, (hodd 0).add_even ((hodd 3).add_odd (hodd 4))⟩
  · -- Anchors 1, 2, 4.
    obtain ⟨x0, y0, h0⟩ := hp 2
    obtain ⟨x1, y1, h1⟩ := hp 4
    refine ⟨![y1, 0, x0, y0, x1], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨hodd 1, h0, by simpa only [Nat.add_comm] using h1⟩
  · -- Anchors 1, 3, 4.
    obtain ⟨x0, y0, h0⟩ := hp 1
    obtain ⟨x1, y1, h1⟩ := hp 4
    refine ⟨![y1, x0, y0, 0, x1], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨h0, hodd 3, by simpa only [Nat.add_comm] using h1⟩
  · -- Anchors 2, 3, 4.
    refine ⟨![0, 0, 0, 0, 0], ?_⟩
    norm_num [Finset.sum_filter, Fin.sum_univ_succ]
    exact ⟨hodd 2, hodd 3, (hodd 0).add_even ((hodd 1).add_odd (hodd 4))⟩

/-- Apply the three-arc parity choice to the actual paths of a quasi-five rope. -/
theorem quasi_five_arithmetic_rope_three_arc_parity {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (q : Fin 5 → V)
    (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1)))
    (hrope : is_quasi_five_arithmetic_rope G X q Q)
    (i j k : Fin 5) (hij : i.val < j.val) (hjk : j.val < k.val) :
    ∃ choice : Fin 5 → Fin 2,
      Odd (∑ t ∈ Finset.univ.filter (fun t : Fin 5 => i.val ≤ t.val ∧ t.val < j.val),
        (Q t (choice t)).length) ∧
      Odd (∑ t ∈ Finset.univ.filter (fun t : Fin 5 => j.val ≤ t.val ∧ t.val < k.val),
        (Q t (choice t)).length) ∧
      Odd (∑ t ∈ Finset.univ.filter (fun t : Fin 5 => k.val ≤ t.val ∨ t.val < i.val),
        (Q t (choice t)).length) := by
  exact rope_three_arc_parity (fun t h => (Q t h).length) hrope.2.2.1 hrope.2.2.2.1
    i j k hij hjk

end TPerfect.Internal
end
