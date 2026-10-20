/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.PrescribedExtension
public import TPerfect.OppositeExtension
public import TPerfect.PositivePartialRopeV2
import TPerfect.Internal.PositiveChainV2Assembly
import Mathlib.Algebra.Ring.Parity

/-! Positive-rope extension steps retaining their actual extension witnesses,
for the construction in the source manuscript. -/

public section
namespace TPerfect.Internal
open scoped Classical

/-- Append one prescribed odd path as both new alternatives of a positive
partial rope, retaining the same potential and actual extension witnesses. -/
theorem rope_prescribed_step_with_extension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (ρ : {n : ℕ // 1 ≤ n ∧ n ≤ 4}) (hρ : ρ.val ≤ 3)
    (q : Fin (ρ.val + 1) → V)
    (Q : (i : Fin ρ.val) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V) (c : ℤ) (hc : 2 ≤ c)
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ρ q Q B C)
    (hpotential : ((c + 1).toNat : ℕ∞) ≤ potential G C (q (Fin.last ρ.val))) :
    ∃ (B' C' : Set V) (q' : V)
      (R : G.Walk (q (Fin.last ρ.val)) q'),
      Odd R.length ∧
      (let qNew : Fin (ρ.val + 1 + 1) → V := Fin.lastCases q' q
       let QNew : (i : Fin (ρ.val + 1)) → Fin 2 →
           G.Walk (qNew i.castSucc) (qNew i.succ) :=
         Fin.lastCases
           (fun _ => R.copy (by simp [qNew]) (by simp [qNew]))
           (fun i h => (Q i h).copy (by simp [qNew]) (by simp [qNew, ← Fin.castSucc_succ]))
       is_positive_partial_rope_v2 G X o s Cstar Bstar q1
         ⟨ρ.val + 1, by omega⟩ qNew QNew B' C') ∧
      (c.toNat : ℕ∞) ≤ potential G C' q' ∧
      is_extension G B C (q (Fin.last ρ.val)) B' C' q' {R, R} := by
  classical
  have hsetting : is_extension_setting G B C (q (Fin.last ρ.val)) := by
    obtain ⟨hrope, _, _, _, hanchors, _, _, _, hP1, _⟩ := hpartial
    let i : Fin ρ.val := ⟨ρ.val - 1, by omega⟩
    have hi : i.succ = Fin.last ρ.val := by
      apply Fin.ext
      dsimp [i]
      omega
    have hlast : q (Fin.last ρ.val) ∉ C := by
      simpa only [hi] using (hanchors i).2
    exact ⟨hrope.1, hlast, hP1.1, hP1.2⟩
  obtain ⟨B', C', q', R, hext, hmod, hpot⟩ :=
    TPerfect.prescribed_extension G c hc 1 (by simp) B C
      (q (Fin.last ρ.val)) hsetting hpotential
  have hodd : Odd R.length := Nat.odd_iff.mpr hmod
  have hextR : is_extension G B C (q (Fin.last ρ.val)) B' C' q' {R, R} := by
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self R)] using hext
  refine ⟨B', C', q', R, hodd, ?_, hpot, hextR⟩
  exact positive_partial_rope_chain_v2 G X o s Cstar Bstar q1 ρ hρ q Q
    B C B' C' q' (fun _ => R) hpartial hextR hodd (Or.inr rfl)


/-- Apply an opposite-parity extension and append its odd and even paths to
an existing positive partial rope, retaining the same potential and actual extension witnesses. -/
theorem rope_opposite_step_with_extension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (ρ : {n : ℕ // 1 ≤ n ∧ n ≤ 4}) (hρ : ρ.val ≤ 3)
    (q : Fin (ρ.val + 1) → V)
    (Q : (i : Fin ρ.val) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V) (c : ℤ) (hc : 2 ≤ c)
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ρ q Q B C)
    (hpotential : ((c + 3).toNat : ℕ∞) ≤ potential G C (q (Fin.last ρ.val))) :
    ∃ (B' C' : Set V) (q' : V)
      (R : Fin 2 → G.Walk (q (Fin.last ρ.val)) q'),
      Odd (R 0).length ∧ Even (R 1).length ∧
      (let qNew : Fin (ρ.val + 1 + 1) → V := Fin.lastCases q' q
       let QNew : (i : Fin (ρ.val + 1)) → Fin 2 →
           G.Walk (qNew i.castSucc) (qNew i.succ) :=
         Fin.lastCases
           (fun h => (R h).copy (by simp [qNew]) (by simp [qNew]))
           (fun i h => (Q i h).copy (by simp [qNew]) (by simp [qNew, ← Fin.castSucc_succ]))
       is_positive_partial_rope_v2 G X o s Cstar Bstar q1
         ⟨ρ.val + 1, by omega⟩ qNew QNew B' C') ∧
      (c.toNat : ℕ∞) ≤ potential G C' q' ∧
      is_extension G B C (q (Fin.last ρ.val)) B' C' q' {R 0, R 1} := by
  classical
  have hsetting : is_extension_setting G B C (q (Fin.last ρ.val)) := by
    obtain ⟨hrope, _, _, _, hanchors, _, _, _, hP1, _⟩ := hpartial
    let i : Fin ρ.val := ⟨ρ.val - 1, by omega⟩
    have hi : i.succ = Fin.last ρ.val := by
      apply Fin.ext
      dsimp [i]
      omega
    have hlast : q (Fin.last ρ.val) ∉ C := by
      simpa only [hi] using (hanchors i).2
    exact ⟨hrope.1, hlast, hP1.1, hP1.2⟩
  obtain ⟨B', C', q', paths, hext, hcard, ⟨Qo, hQo, hodd⟩,
      ⟨Qe, hQe, heven⟩, hpot⟩ :=
    TPerfect.opposite_extension G c hc B C (q (Fin.last ρ.val)) hsetting hpotential
  have hne : Qo ≠ Qe := by
    intro h
    exact (Nat.not_even_iff_odd.mpr hodd) (h ▸ heven)
  have hpaths : paths = {Qo, Qe} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hQo
      · exact hQe
    · rw [hcard, Finset.card_pair hne]
  let R : Fin 2 → G.Walk (q (Fin.last ρ.val)) q' := ![Qo, Qe]
  have hextR : is_extension G B C (q (Fin.last ρ.val)) B' C' q' {R 0, R 1} := by
    simpa only [hpaths, R, Matrix.cons_val_zero, Matrix.cons_val_one] using hext
  have hoddR : Odd (R 0).length := hodd
  have hevenR : Even (R 1).length := heven
  refine ⟨B', C', q', R, hoddR, hevenR, ?_, hpot, hextR⟩
  exact positive_partial_rope_chain_v2 G X o s Cstar Bstar q1 ρ hρ q Q
    B C B' C' q' R hpartial hextR hoddR (Or.inl hevenR)


end TPerfect.Internal
end
