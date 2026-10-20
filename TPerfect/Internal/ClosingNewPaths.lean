module

public import TPerfect.PositivePartialRopeV2
import TPerfect.Internal.ClosingOldRopeAvoidance
import TPerfect.Internal.ClosingDistanceBounds
import TPerfect.Internal.PositiveChainV2Assembly
import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.RopeLevelSeparation

/-! Concatenating the actual closing paths, the source manuscript. -/

public section
namespace TPerfect.Internal
open SimpleGraph

theorem closing_new_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V) (q : Fin 5 → V)
    (Q : (i : Fin 4) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V)
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ⟨4, by omega⟩ q Q B C)
    (u v : V) (hfar : ∀ i : Fin 5, (6 : ℕ∞) ≤ G.edist (q i) u ∧ (6 : ℕ∞) ≤ G.edist (q i) v)
    (BB : Finset V) (hBB : ∀ z ∈ BB, z ∈ B ∧ (G.Adj z u ∨ G.Adj z v))
    (b : V) (hb : b ∈ BB)
    (S1 S2 : G.Walk (q (Fin.last 4)) b)
    (hS1 : S1.IsPath ∧ S1.toSubgraph.IsInduced)
    (hS2 : S2.IsPath ∧ S2.toSubgraph.IsInduced)
    (hpar : S1.length % 2 ≠ S2.length % 2)
    (hsup1 : ∀ x ∈ S1.support, x ∈ C ∪ {q (Fin.last 4)} ∨ x ∈ BB)
    (hsup2 : ∀ x ∈ S2.support, x ∈ C ∪ {q (Fin.last 4)} ∨ x ∈ BB)
    (a2 : V) (ha2 : a2 ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1})
    (hab : G.Adj a2 b) (hother : ∀ z ∈ BB, z ≠ b → ¬ G.Adj a2 z)
    (hanti : ∀ z ∈ C ∪ {q (Fin.last 4)}, ¬ G.Adj a2 z)
    (a1 : V) (ha1 : a1 ∈ Subtype.val '' {x : X | (G.induce X).dist o x = s - 1})
    (ha1q : G.Adj a1 q1) (P : G.Walk a2 a1)
    (hP : P.IsPath ∧ P.toSubgraph.IsInduced)
    (hsupP : ∀ x ∈ P.support, x = a1 ∨ x = a2 ∨
      x ∈ Subtype.val '' {v : X | (G.induce X).dist o v ≤ s - 2}) :
    ∃ R : Fin 2 → G.Walk (q (Fin.last 4)) (q 0),
      (∀ j, (R j).IsPath ∧ (R j).toSubgraph.IsInduced) ∧
      Odd (R 0).length ∧ Even (R 1).length ∧
      (∀ j, ∀ x ∈ (R j).support, x ∈ X) ∧
      ∀ (j : Fin 2) (i : Fin 4) (h : Fin 2),
        (∀ x ∈ (Q i h).support, x ∈ (R j).support → x = q 0 ∨ x = q (Fin.last 4)) ∧
        (∀ x ∈ (Q i h).support, x ≠ q 0 → x ≠ q (Fin.last 4) →
          ∀ y ∈ (R j).support, y ≠ q 0 → y ≠ q (Fin.last 4) → ¬ G.Adj x y) := by
  classical
  have hav := closing_old_rope_avoidance G X o s Cstar Bstar q1 q Q B C hpartial
    u v hfar BB hBB b hb a2 ha2 hab a1 ha1 ha1q
  obtain ⟨hrope, hfirst, hB, hC, hanchors, _, _, _, _, hP2, hP3, _, hP5, hP6⟩ := hpartial
  have hs : 6 ≤ s := hrope.2.2.1
  let Lev : ℕ → Set V := fun n => Subtype.val '' {x : X | (G.induce X).dist o x = n}
  let Low : Set V := Subtype.val '' {x : X | (G.induce X).dist o x ≤ s - 2}
  let Upper : Set V := (C ∪ {q (Fin.last 4)}) ∪ (BB : Set V)
  have hlevel_eq {m n : ℕ} {x : V} (hm : x ∈ Lev m) (hn : x ∈ Lev n) : m = n := by
    obtain ⟨a, ha, rfl⟩ := hm
    obtain ⟨d, hd, he⟩ := hn
    have he' : d = a := Subtype.ext he
    subst d
    exact ha.symm.trans hd
  have hCstar : ∀ x ∈ Cstar, x ∈ Lev (s + 1) := by
    intro x hx
    obtain ⟨D, hD⟩ := hrope.2.2.2.1
    rw [← hD] at hx
    obtain ⟨z, _, rfl⟩ := hx
    exact z.property
  have hBstar : ∀ x ∈ Bstar, x ∈ Lev s := by
    intro x hx
    rw [hrope.2.2.2.2.1] at hx
    exact hx
  have hq1 : q1 ∈ Lev s := hBstar q1 hrope.2.2.2.2.2.1
  have hCq : ∀ x ∈ C ∪ {q (Fin.last 4)}, x ∈ Lev (s + 1) := by
    rintro x (hx | hx)
    · exact hCstar x (hC hx)
    · subst x
      exact hCstar _ (hanchors (3 : Fin 4)).1
  have hUp : ∀ x ∈ Upper, x ∈ Lev s ∨ x ∈ Lev (s + 1) := by
    rintro x (hx | hx)
    · exact Or.inr (hCq x hx)
    · exact Or.inl (hBstar x (hB (hBB x hx).1))
  have hOldHigh : ∀ (i : Fin 4) (h : Fin 2) x, x ∈ (Q i h).support →
      x ∈ Lev s ∨ x ∈ Lev (s + 1) := by
    intro i h x hx
    rcases hP5 i h hx with (hc | hq) | hball
    · exact Or.inr (hCstar x hc)
    · exact Or.inl (hq ▸ hq1)
    · exact Or.inl (hBstar x hball.1)
  have hLevX : ∀ k x, x ∈ Lev k → x ∈ X := by
    rintro k x ⟨y, _, rfl⟩
    exact y.property
  have hPlev : ∀ x ∈ P.support, ∃ k, k ≤ s - 1 ∧ x ∈ Lev k := by
    intro x hx
    rcases hsupP x hx with rfl | rfl | ⟨y, hy, rfl⟩
    · exact ⟨s - 1, le_rfl, ha1⟩
    · exact ⟨s - 1, le_rfl, ha2⟩
    · change (G.induce X).dist o y ≤ s - 2 at hy
      exact ⟨_, by omega, y, rfl, rfl⟩
  have hlowNotHigh : ∀ k, k ≤ s - 1 → ∀ x, x ∈ Lev k →
      ¬ (x ∈ Lev s ∨ x ∈ Lev (s + 1)) := by
    intro k hk x hx hh
    rcases hh with hh | hh
    · have := hlevel_eq hx hh
      omega
    · have := hlevel_eq hx hh
      omega
  have hsep := rope_level_separation G X o s Cstar Bstar q1 hrope
  have hLowAnti : ∀ z ∈ Low, ∀ x, x ∈ Lev s ∨ x ∈ Lev (s + 1) → ¬ G.Adj z x := by
    rintro z ⟨zX, hz, rfl⟩ x hh
    change (G.induce X).dist o zX ≤ s - 2 at hz
    rcases hh with hx | hx
    · exact hsep _ s (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega)
        zX.val ⟨zX, rfl, rfl⟩ x hx
    · exact hsep _ (s + 1) (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega)
        zX.val ⟨zX, rfl, rfl⟩ x hx
  have hBBfar : ∀ z ∈ BB, ∀ i : Fin 5, (5 : ℕ∞) ≤ G.edist (q i) z := by
    intro z hz i
    rcases (hBB z hz).2 with hu | hv
    · exact closing_adjacent_distance_lower G (q i) z u 5 hu (hfar i).1
    · exact closing_adjacent_distance_lower G (q i) z v 5 hv (hfar i).2
  have ha1q0 : G.Adj a1 (q 0) := hfirst.symm ▸ ha1q
  obtain ⟨_, _, _, _, ha2q0, ha1BB⟩ := closing_distance_bounds G q BB b a2 a1
    hb hBBfar hP3 hab ha1q0
  have ha1Up : ∀ x ∈ Upper, ¬ G.Adj a1 x := by
    rintro x (hx | hx)
    · exact hsep (s - 1) (s + 1) (by rw [Nat.dist_eq_sub_of_le (by omega)]; omega)
        a1 ha1 x (hCq x hx)
    · exact ha1BB x hx
  have hqUpFar : ∀ x ∈ Upper, (5 : ℕ∞) ≤ G.edist q1 x := by
    rintro x (hx | hx)
    · have hd := hP2.2 (0 : Fin 4) x hx
      rw [show (0 : Fin 4).castSucc = (0 : Fin 5) from rfl, hfirst] at hd
      exact (by norm_num : (5 : ℕ∞) ≤ 6).trans hd
    · simpa only [hfirst] using hBBfar x hx 0
  have hqUpNe : ∀ x ∈ Upper, x ≠ q1 := by
    intro x hx he
    have hd := hqUpFar x hx
    rw [he, G.edist_self] at hd
    norm_num at hd
  have hqUpAnti : ∀ x ∈ Upper, ¬ G.Adj x q1 := by
    intro x hx hadj
    have hd := hqUpFar x hx
    rw [G.edist_eq_one_iff_adj.mpr hadj.symm] at hd
    norm_num at hd
  have hbuild (S : G.Walk (q (Fin.last 4)) b)
      (hS : S.IsPath ∧ S.toSubgraph.IsInduced) (hsupS : ∀ x ∈ S.support, x ∈ Upper) :
      ∃ T : G.Walk (q (Fin.last 4)) (q 0),
        T.IsPath ∧ T.toSubgraph.IsInduced ∧ T.length = S.length + P.length + 2 ∧
        (∀ x ∈ T.support, x ∈ X) ∧
        ∀ (i : Fin 4) (h : Fin 2),
          (∀ x ∈ (Q i h).support, x ∈ T.support → x = q 0 ∨ x = q (Fin.last 4)) ∧
          (∀ x ∈ (Q i h).support, x ≠ q 0 → x ≠ q (Fin.last 4) →
            ∀ y ∈ T.support, y ≠ q 0 → y ≠ q (Fin.last 4) → ¬ G.Adj x y) := by
    have ha2fresh : a2 ∉ S.support := fun hx =>
      hlowNotHigh (s - 1) le_rfl a2 ha2 (hUp a2 (hsupS a2 hx))
    have hnochord : ∀ x ∈ S.support, G.Adj x a2 → x = b := by
      intro x hx hadj
      rcases hsupS x hx with hx | hx
      · exact (hanti x hx hadj.symm).elim
      · by_contra hn
        exact hother x hx hn hadj.symm
    obtain ⟨hSa, hiSa⟩ := isPath_and_isInduced_concat_of_no_chord S hS.1 hS.2 ha2fresh hab.symm hnochord
    let Sa := S.concat hab.symm
    have hSasupp : ∀ x ∈ Sa.support, x ∈ S.support ∨ x = a2 := by
      intro x hx
      simpa only [Sa, Walk.support_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] using hx
    have hinter : ∀ x ∈ Sa.support, x ∈ P.support → x = a2 := by
      intro x hx hp
      rcases hSasupp x hx with hx | hx
      · obtain ⟨k, hk, hxk⟩ := hPlev x hp
        exact (hlowNotHigh k hk x hxk (hUp x (hsupS x hx))).elim
      · exact hx
    have hcross : ∀ x ∈ Sa.support, x ≠ a2 → ∀ y ∈ P.support, y ≠ a2 → ¬ G.Adj x y := by
      intro x hx hxa y hy hya hxy
      have hxS := (hSasupp x hx).resolve_right hxa
      rcases hsupP y hy with rfl | rfl | hylow
      · exact ha1Up x (hsupS x hxS) hxy.symm
      · exact hya rfl
      · exact hLowAnti y hylow x (hUp x (hsupS x hxS)) hxy.symm
    have hSP := chain_v2_append_isPath Sa P hSa hP.1 hinter
    have hiSP := chain_v2_append_isInduced Sa P hiSa hP.2 hcross
    let SP := Sa.append P
    have hSPsupp : ∀ x ∈ SP.support, x ∈ S.support ∨ x ∈ P.support := by
      intro x hx
      rw [Walk.mem_support_append_iff] at hx
      rcases hx with hx | hx
      · rcases hSasupp x hx with hx | rfl
        · exact Or.inl hx
        · exact Or.inr P.start_mem_support
      · exact Or.inr hx
    have hqfresh : q1 ∉ SP.support := by
      intro hx
      rcases hSPsupp q1 hx with hx | hx
      · exact hqUpNe q1 (hsupS q1 hx) rfl
      · obtain ⟨k, hk, hxk⟩ := hPlev q1 hx
        exact hlowNotHigh k hk q1 hxk (Or.inl hq1)
    have hqnochord : ∀ x ∈ SP.support, G.Adj x q1 → x = a1 := by
      intro x hx hxq
      rcases hSPsupp x hx with hx | hx
      · exact (hqUpAnti x (hsupS x hx) hxq).elim
      · rcases hsupP x hx with hx | rfl | hx
        · exact hx
        · exact (ha2q0 (hfirst.symm ▸ hxq)).elim
        · exact (hLowAnti x hx q1 (Or.inl hq1) hxq).elim
    obtain ⟨hT, hiT⟩ := isPath_and_isInduced_concat_of_no_chord SP hSP hiSP hqfresh ha1q hqnochord
    let T := (SP.concat ha1q).copy rfl hfirst.symm
    have hTsupp : ∀ x ∈ T.support, x ∈ S.support ∨ x ∈ P.support ∨ x = q1 := by
      intro x hx
      simp only [T, Walk.support_copy, Walk.support_concat, List.concat_eq_append,
        List.mem_append, List.mem_singleton] at hx
      exact hx.elim (fun hx => (hSPsupp x hx).elim Or.inl (fun hx => Or.inr (Or.inl hx)))
        (fun hx => Or.inr (Or.inr hx))
    refine ⟨T, (Walk.isPath_copy _ _ _).mpr hT, ?_, ?_, ?_, ?_⟩
    · dsimp only [T]
      rw [chain_v2_copy_toSubgraph]
      exact hiT
    · simp only [T, SP, Sa, Walk.length_copy, Walk.length_concat, Walk.length_append]
      omega
    · intro x hx
      rcases hTsupp x hx with hx | hx | heq
      · exact (hUp x (hsupS x hx)).elim (hLevX s x) (hLevX (s + 1) x)
      · obtain ⟨k, _, hk⟩ := hPlev x hx
        exact hLevX k x hk
      · exact heq ▸ hLevX s q1 hq1
    · intro i h
      have havih := hav i h
      refine ⟨?_, ?_⟩
      · intro x hxold hxnew
        rcases hTsupp x hxnew with hx | hx | hx
        · rcases hsupS x hx with (hc | hlast) | hbb
          · by_cases heq : x = q (Fin.last 4)
            · exact Or.inr heq
            · exact (hP6.1 x ⟨⟨i, h, hxold⟩, heq⟩ (Or.inr hc)).elim
          · exact Or.inr hlast
          · exact ((havih.1 x hbb).1 hxold).elim
        · rcases hsupP x hx with heq | heq | hlow
          · have hxhigh := hOldHigh i h x hxold
            rw [heq] at hxhigh
            exact (hlowNotHigh (s - 1) le_rfl a1 ha1 hxhigh).elim
          · exact (havih.2.1.1 (heq ▸ hxold)).elim
          · exact ((havih.2.2.2 x hlow).1 hxold).elim
        · exact Or.inl (hx.trans hfirst.symm)
      · intro x hx hx0 hxl y hy hy0 hyl hxy
        rcases hTsupp y hy with hy | hy | hy
        · rcases hsupS y hy with (hc | heq) | hbb
          · exact hP2.1 y hc x ⟨⟨i, h, hx⟩, hxl⟩ hxy.symm
          · exact hyl heq
          · exact (havih.1 y hbb).2 x hx hxy.symm
        · rcases hsupP y hy with rfl | rfl | hlow
          · exact hx0 ((havih.2.2.1 x hx hxy.symm).trans hfirst.symm)
          · exact havih.2.1.2 x hx hxy.symm
          · exact (havih.2.2.2 y hlow).2 x hx hxy.symm
        · exact hy0 (hy.trans hfirst.symm)
  obtain ⟨T1, ht1, hi1, hl1, hx1, hv1⟩ := hbuild S1 hS1 hsup1
  obtain ⟨T2, ht2, hi2, hl2, hx2, hv2⟩ := hbuild S2 hS2 hsup2
  have htpar : T1.length % 2 ≠ T2.length % 2 := by rw [hl1, hl2]; omega
  by_cases ho : T1.length % 2 = 1
  · refine ⟨![T1, T2], ?_, Nat.odd_iff.mpr ho, ?_, ?_, ?_⟩
    · intro j; fin_cases j
      · exact ⟨ht1, hi1⟩
      · exact ⟨ht2, hi2⟩
    · exact Nat.even_iff.mpr (by change T2.length % 2 = 0; omega)
    · intro j; fin_cases j
      · exact hx1
      · exact hx2
    · intro j; fin_cases j
      · exact hv1
      · exact hv2
  · refine ⟨![T2, T1], ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j
      · exact ⟨ht2, hi2⟩
      · exact ⟨ht1, hi1⟩
    · exact Nat.odd_iff.mpr (by change T2.length % 2 = 1; omega)
    · exact Nat.even_iff.mpr (by change T1.length % 2 = 0; omega)
    · intro j; fin_cases j
      · exact hx2
      · exact hx1
    · intro j; fin_cases j
      · exact hv2
      · exact hv1

end TPerfect.Internal
end
