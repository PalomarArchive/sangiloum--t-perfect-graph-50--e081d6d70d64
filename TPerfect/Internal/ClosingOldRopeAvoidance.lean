module

public import TPerfect.PositivePartialRopeV2
import TPerfect.Internal.RopeLevelSeparation
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Old-rope avoidance in Closing, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

private theorem edist_le_next_of_adj {V : Type*} {G : SimpleGraph V}
    {a b c : V} (n : ℕ) (h : G.edist a b ≤ (n : ℕ∞)) (hbc : G.Adj b c) :
    G.edist a c ≤ ((n + 1 : ℕ) : ℕ∞) := by
  calc
    G.edist a c ≤ G.edist a b + G.edist b c := G.edist_triangle
    _ ≤ (n : ℕ∞) + 1 := add_le_add h (G.edist_eq_one_iff_adj.mpr hbc).le
    _ = ((n + 1 : ℕ) : ℕ∞) := by simp only [Nat.cast_add, Nat.cast_one]

/-- The supplied covering vertices and lower-level vertices avoid the old
four-segment rope, with only the permitted a1–q1 attachment remaining. -/
theorem closing_old_rope_avoidance {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (q : Fin 5 → V)
    (Q : (i : Fin 4) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V)
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1
      ⟨4, by omega⟩ q Q B C)
    (u v : V)
    (hfar : ∀ i : Fin 5, (6 : ℕ∞) ≤ G.edist (q i) u ∧
      (6 : ℕ∞) ≤ G.edist (q i) v)
    (BB : Finset V)
    (hBB : ∀ z ∈ BB, z ∈ B ∧ (G.Adj z u ∨ G.Adj z v))
    (b : V) (hb : b ∈ BB)
    (a2 : V)
    (ha2 : a2 ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1})
    (ha2b : G.Adj a2 b)
    (a1 : V)
    (ha1 : a1 ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1})
    (ha1q : G.Adj a1 q1) :
    ∀ (i : Fin 4) (h : Fin 2),
      (∀ z ∈ BB, z ∉ (Q i h).support ∧ ∀ x ∈ (Q i h).support, ¬ G.Adj z x) ∧
      (a2 ∉ (Q i h).support ∧ ∀ x ∈ (Q i h).support, ¬ G.Adj a2 x) ∧
      (∀ x ∈ (Q i h).support, G.Adj a1 x → x = q1) ∧
      (∀ z ∈ Subtype.val '' {x : X | (G.induce X).dist o x ≤ s - 2},
        z ∉ (Q i h).support ∧ ∀ x ∈ (Q i h).support, ¬ G.Adj z x) := by
  obtain ⟨hrope, hfirst, hB, _, _, _, _, _, _, _, hP3, hP4, hP5, _⟩ := hpartial
  have hs : 6 ≤ s := hrope.2.2.1
  let Lev : ℕ → Set V := fun n => Subtype.val '' {x : X | (G.induce X).dist o x = n}
  have hlevel_eq {m n : ℕ} {x : V} (hm : x ∈ Lev m) (hn : x ∈ Lev n) : m = n := by
    obtain ⟨a, ha, rfl⟩ := hm
    obtain ⟨d, hd, hda⟩ := hn
    have hda' : d = a := Subtype.ext hda
    subst d
    exact ha.symm.trans hd
  have hBlevel : ∀ x ∈ Bstar, x ∈ Lev s := by
    intro x hx
    rw [hrope.2.2.2.2.1] at hx
    exact hx
  have hClevel : ∀ x ∈ Cstar, x ∈ Lev (s + 1) := by
    intro x hx
    obtain ⟨D, hD⟩ := hrope.2.2.2.1
    rw [← hD] at hx
    obtain ⟨z, _, rfl⟩ := hx
    exact z.property
  have hq1level : q1 ∈ Lev s := hBlevel q1 hrope.2.2.2.2.2.1
  have hsep := rope_level_separation G X o s Cstar Bstar q1 hrope
  have hBBnotNear : ∀ (j : Fin 5) z, z ∈ BB → ¬ G.edist (q j) z ≤ (4 : ℕ∞) := by
    intro j z hz hnear
    rcases (hBB z hz).2 with hzu | hzv
    · have hle := edist_le_next_of_adj 4 hnear hzu
      have hbad := (hfar j).1.trans hle
      norm_num at hbad
    · have hle := edist_le_next_of_adj 4 hnear hzv
      have hbad := (hfar j).2.trans hle
      norm_num at hbad
  have ha2notNear : ∀ j : Fin 5, ¬ G.edist (q j) a2 ≤ (3 : ℕ∞) := by
    intro j hnear
    exact hBBnotNear j b hb (edist_le_next_of_adj 3 hnear ha2b)
  have ha1notNear : ∀ i : Fin 4, ¬ G.edist (q i.succ) a1 ≤ (3 : ℕ∞) := by
    intro i hnear
    have hle := edist_le_next_of_adj 3 hnear ha1q
    have hdist := hP3 0 i.succ (Fin.succ_pos i)
    rw [hfirst, G.edist_comm] at hdist
    have hbad := hdist.trans hle
    norm_num at hbad
  have hold : ∀ (i : Fin 4) (h : Fin 2) x, x ∈ (Q i h).support →
      x ∈ Lev s ∨ x ∈ Lev (s + 1) := by
    intro i h x hx
    rcases hP5 i h hx with (hc | hq) | hball
    · exact Or.inr (hClevel x hc)
    · exact Or.inl (hq ▸ hq1level)
    · exact Or.inl (hBlevel x hball.1)
  intro i h
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ?_⟩
    · intro hzQ
      rcases hP5 i h hzQ with (hc | hq) | hball
      · have heq := hlevel_eq (hBlevel z (hB (hBB z hz).1)) (hClevel z hc)
        omega
      · have heq : z = q 0 := by simpa only [hfirst, Set.mem_singleton_iff] using hq
        apply hBBnotNear 0 z hz
        rw [heq, G.edist_self]
        norm_num
      · apply hBBnotNear i.succ z hz
        exact hball.2.trans (by norm_num)
    · intro x hx hzx
      have hxball : x ∈ closedBall G (q i.succ) 3 := by
        by_contra hn
        exact hP4 i h z (hBB z hz).1 x ⟨hx, hn⟩ hzx
      exact hBBnotNear i.succ z hz (edist_le_next_of_adj 3 hxball hzx.symm)
  · intro ha2Q
    rcases hold i h a2 ha2Q with hl | hl
    · have heq := hlevel_eq ha2 hl
      omega
    · have heq := hlevel_eq ha2 hl
      omega
  · intro x hx ha2x
    rcases hP5 i h hx with (hc | hq) | hball
    · exact hsep (s - 1) (s + 1)
        (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega) a2 ha2 x (hClevel x hc) ha2x
    · apply ha2notNear 0
      rw [hfirst]
      have hqa2 : G.Adj q1 a2 := hq ▸ ha2x.symm
      exact (G.edist_eq_one_iff_adj.mpr hqa2).le.trans (by norm_num)
    · exact ha2notNear i.succ (edist_le_next_of_adj 2 hball.2 ha2x.symm)
  · intro x hx ha1x
    rcases hP5 i h hx with (hc | hq) | hball
    · exact (hsep (s - 1) (s + 1)
        (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega) a1 ha1 x (hClevel x hc) ha1x).elim
    · exact hq
    · exact (ha1notNear i (edist_le_next_of_adj 2 hball.2 ha1x.symm)).elim
  · intro z hz
    obtain ⟨zX, hzX, rfl⟩ := hz
    let k := (G.induce X).dist o zX
    have hk : k ≤ s - 2 := hzX
    have hzlev : zX.val ∈ Lev k := ⟨zX, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · intro hzQ
      rcases hold i h zX.val hzQ with hl | hl
      · have heq := hlevel_eq hzlev hl
        omega
      · have heq := hlevel_eq hzlev hl
        omega
    · intro x hx
      rcases hold i h x hx with hl | hl
      · exact hsep k s (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega) zX.val hzlev x hl
      · exact hsep k (s + 1) (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega) zX.val hzlev x hl

end TPerfect.Internal
end
