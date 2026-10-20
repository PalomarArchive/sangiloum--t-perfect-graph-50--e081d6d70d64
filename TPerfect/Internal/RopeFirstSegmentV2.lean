module
public import TPerfect.Extension
public import TPerfect.PositivePartialRopeV2
import Mathlib.Tactic.FinCases

public section
namespace TPerfect.Internal

theorem rope_first_segment_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (B' C' : Set V) (q' : V) (Q : G.Walk q1 q')
    (hrope : is_rope_setting G X o s Cstar Bstar q1)
    (hext : is_extension G Bstar Cstar q1 B' C' q' {Q})
    (hodd : Odd Q.length) :
    let q : Fin 2 → V := ![q1, q']
    let paths : (i : Fin 1) → Fin 2 → G.Walk (q i.castSucc) (q i.succ) :=
      fun i _ => Q.copy (by fin_cases i; rfl) (by fin_cases i; rfl)
    is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ⟨1, by decide⟩ q paths B' C'
 := by
  classical
  obtain ⟨hsetting, hB, hC, hq, _hcard, hconn, hcover, hdist, hqB, hpaths⟩ := hext
  obtain ⟨hpath, hind, hsupport, hE2, hE3, hE4⟩ := hpaths Q (Finset.mem_singleton_self Q)
  have hdis : Disjoint Bstar Cstar := hsetting.2.2.1.1
  have hqC : q1 ∉ Cstar := hsetting.2.1
  dsimp only [is_positive_partial_rope_v2]
  refine ⟨hrope, rfl, hB, hC, ?_, ?_, ?_, ?_, ⟨hcover, hconn⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exact hq
  · intro i h
    fin_cases i
    exact ⟨hpath, hind⟩
  · intro i
    fin_cases i
    exact ⟨hodd, Or.inr rfl⟩
  · intro choice
    refine ⟨Q, hpath, hind, ?_⟩
    rw [iSup_unique]
    rfl
  · constructor
    · rintro c hc x ⟨⟨i, h, hx⟩, hne⟩
      fin_cases i
      exact hE4 c hc x hx hne
    · intro i x hx
      fin_cases i
      exact hdist x hx
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (lt_irrefl _ hij)
    · exact hdist q' (Or.inr rfl)
    · exact False.elim (Nat.not_lt_zero 1 hij)
    · exact False.elim (lt_irrefl _ hij)
  · intro i h b hb x hx
    fin_cases i
    exact hE2 b hb x hx.1 hx.2
  · intro i h x hx
    fin_cases i
    rcases hE3 x hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr hx.1
  · constructor
    · rintro x ⟨⟨i, h, hx⟩, _hne⟩
      fin_cases i
      rcases hsupport x hx with (hx | hx) | hx
      · rintro (hb | hc)
        · exact Set.disjoint_left.mp hdis (hB hb) hx.1
        · exact hx.2 hc
      · rintro (hb | hc)
        · exact hx.2 hb
        · exact Set.disjoint_left.mp hdis hx.1 (hC hc)
      · have heq : x = q1 := hx
        subst x
        rintro (hb | hc)
        · exact hqB hb
        · exact hqC (hC hc)
    · intro hb
      exact Set.disjoint_left.mp hdis (hB hb) hq.1

end TPerfect.Internal
