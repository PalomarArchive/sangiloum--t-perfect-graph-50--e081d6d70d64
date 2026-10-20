module
public import TPerfect.PrescribedExtension
public import TPerfect.Internal.RopeFirstSegmentV2
import TPerfect.Internal.RopeSettingExtension

/-! The first prescribed extension in the four-stage rope construction. -/

public section
namespace TPerfect.Internal

/-- Potential at least eleven produces the first odd, duplicated rope segment. -/
theorem rope_first_extension_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (hrope : is_rope_setting G X o s Cstar Bstar q1)
    (hpot : (11 : ℕ∞) ≤ potential G Cstar q1) :
    ∃ (B1 C1 : Set V) (q2 : V) (Q1 : G.Walk q1 q2),
      (let q : Fin 2 → V := ![q1, q2]
       let paths : (i : Fin 1) → Fin 2 → G.Walk (q i.castSucc) (q i.succ) :=
         fun i _ => Q1.copy (by fin_cases i; rfl) (by fin_cases i; rfl)
       is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ⟨1, by decide⟩
         q paths B1 C1) ∧
      (10 : ℕ∞) ≤ potential G C1 q2 := by
  have hsetting := (rope_setting_extension G X o s Cstar Bstar q1 hrope).2.2.2
  obtain ⟨B1, C1, q2, Q1, hext, hparity, hpotential⟩ :=
    TPerfect.prescribed_extension G 10 (by norm_num) 1 (by simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true]) Bstar Cstar q1 hsetting hpot
  exact ⟨B1, C1, q2, Q1,
    rope_first_segment_v2 G X o s Cstar Bstar q1 B1 C1 q2 Q1 hrope
      hext (Nat.odd_iff.mpr hparity), hpotential⟩

end TPerfect.Internal
