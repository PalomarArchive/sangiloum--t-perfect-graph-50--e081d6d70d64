module
public import TPerfect.Extension
public import TPerfect.PositivePartialRopeV2
import TPerfect.Internal.PositiveChainV2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

public section
namespace TPerfect.Internal
open SimpleGraph

theorem chain_v2_copy_toSubgraph {V : Type*} {G : SimpleGraph V} {u v u' v'}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).toSubgraph = p.toSubgraph := by
  subst u'
  subst v'
  rfl

theorem chain_v2_fin_iSup_split {α : Type*} [CompleteLattice α] {n : ℕ} (f : Fin (n+1) → α) :
    (⨆ i, f i) = (⨆ i : Fin n, f i.castSucc) ⊔ f (Fin.last n) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_sup_right
    · exact (le_iSup (fun j : Fin n => f j.castSucc) j).trans le_sup_left
  · apply sup_le
    · exact iSup_le fun i => le_iSup f i.castSucc
    · exact le_iSup f (Fin.last n)

theorem chain_v2_append_isPath {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (r : G.Walk v w) (hp : p.IsPath) (hr : r.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ r.support → x = v) :
    (p.append r).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hr.support_nodup.tail, ?_⟩
  intro x hx hxt
  have hxv := hinter x hx (List.mem_of_mem_tail hxt)
  subst x
  have hvnot : v ∉ r.support.tail := by
    have hnd := hr.support_nodup
    rw [← r.cons_tail_support, List.nodup_cons] at hnd
    exact hnd.1
  exact hvnot hxt

theorem chain_v2_append_isInduced {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w)
    (hp : p.toSubgraph.IsInduced) (hq : q.toSubgraph.IsInduced)
    (hc : ∀ a ∈ p.support, a ≠ v → ∀ b ∈ q.support, b ≠ v → ¬ G.Adj a b) :
    (p.append q).toSubgraph.IsInduced := by
  rw [Walk.toSubgraph_append]
  intro a ha b hb hab
  simp only [Subgraph.verts_sup, Set.mem_union, Walk.mem_verts_toSubgraph] at ha hb
  rw [Subgraph.sup_adj]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (hp (p.mem_verts_toSubgraph.mpr ha) (p.mem_verts_toSubgraph.mpr hb) hab)
  · by_cases hav : a = v
    · subst a
      exact Or.inr (hq q.start_mem_verts_toSubgraph (q.mem_verts_toSubgraph.mpr hb) hab)
    · by_cases hbv : b = v
      · subst b
        exact Or.inl (hp (p.mem_verts_toSubgraph.mpr ha) p.end_mem_verts_toSubgraph hab)
      · exact (hc a ha hav b hb hbv hab).elim
  · by_cases hav : a = v
    · subst a
      exact Or.inl (hp p.end_mem_verts_toSubgraph (p.mem_verts_toSubgraph.mpr hb) hab)
    · by_cases hbv : b = v
      · subst b
        exact Or.inr (hq (q.mem_verts_toSubgraph.mpr ha) q.start_mem_verts_toSubgraph hab)
      · exact (hc b hb hbv a ha hav hab.symm).elim
  · exact Or.inr (hq (q.mem_verts_toSubgraph.mpr ha) (q.mem_verts_toSubgraph.mpr hb) hab)

theorem positive_partial_rope_chain_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (ρ : {n : ℕ // 1 ≤ n ∧ n ≤ 4}) (hρ : ρ.val ≤ 3)
    (q : Fin (ρ.val + 1) → V)
    (Q : (i : Fin ρ.val) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C B' C' : Set V) (q' : V)
    (R : Fin 2 → G.Walk (q (Fin.last ρ.val)) q')
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ρ q Q B C)
    (hext : is_extension G B C (q (Fin.last ρ.val)) B' C' q'
      (by classical exact {R 0, R 1}))
    (hodd : Odd (R 0).length)
    (hparity : Even (R 1).length ∨ R 1 = R 0) :
    let qNew : Fin (ρ.val + 1 + 1) → V := Fin.lastCases q' q
    let QNew : (i : Fin (ρ.val + 1)) → Fin 2 →
        G.Walk (qNew i.castSucc) (qNew i.succ) :=
      Fin.lastCases
        (fun h => (R h).copy (by simp [qNew]) (by simp [qNew]))
        (fun i h => (Q i h).copy (by simp [qNew]) (by simp [qNew, ← Fin.castSucc_succ]))
    is_positive_partial_rope_v2 G X o s Cstar Bstar q1
      ⟨ρ.val + 1, by omega⟩ qNew QNew B' C' := by
  classical
  have hRmem : ∀ h : Fin 2, R h ∈ ({R 0, R 1} : Finset _) := by
    intro h
    have hh : h = 0 ∨ h = 1 := by omega
    rcases hh with rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
  have hsep := positive_chain_v2_separation G X o s Cstar Bstar q1 ρ q Q
    B C B' C' q' {R 0, R 1} hpartial hext
  obtain ⟨hsetting, hfirst, hB, hC, hanchors, hQ, hQpar, hselect,
    hP1, hP2, hP3, hP4, hP5, hP6⟩ := hpartial
  obtain ⟨_hextsetting, hB', hC', hq', _hcard, hconn, hcover, hdist, hlastB', hR⟩ := hext
  have hRdata := fun h => hR (R h) (hRmem h)
  have hBC : Disjoint B C := hP1.1.1
  have hlastC : q (Fin.last ρ.val) ∈ Cstar \ C := by
    let i : Fin ρ.val := ⟨ρ.val-1, by omega⟩
    have hi : i.succ = Fin.last ρ.val := by
      apply Fin.ext
      dsimp [i]
      omega
    simpa only [hi] using hanchors i
  let qNew : Fin (ρ.val + 1 + 1) → V := Fin.lastCases q' q
  let QNew : (i : Fin (ρ.val + 1)) → Fin 2 →
      G.Walk (qNew i.castSucc) (qNew i.succ) :=
    Fin.lastCases
      (fun h => (R h).copy (by simp [qNew]) (by simp [qNew]))
      (fun i h => (Q i h).copy (by simp [qNew]) (by simp [qNew, ← Fin.castSucc_succ]))
  have qOld (i : Fin (ρ.val+1)) : qNew i.castSucc = q i := by simp only [qNew, Fin.lastCases_castSucc]
  have qLast : qNew (Fin.last (ρ.val+1)) = q' := by simp only [qNew, Fin.lastCases_last]
  have QOld (i : Fin ρ.val) (h : Fin 2) : (QNew i.castSucc h).support = (Q i h).support := by
    simp only [QNew, Fin.lastCases_castSucc, Walk.support_copy]
  have QLast (h : Fin 2) : (QNew (Fin.last ρ.val) h).support = (R h).support := by
    simp only [QNew, Fin.lastCases_last, Walk.support_copy]
  have hretained : C' ∪ {q'} ⊆ C := by
    rintro x (hx | hx)
    · exact hC' hx
    · exact hx ▸ hq'.1
  change is_positive_partial_rope_v2 G X o s Cstar Bstar q1
    ⟨ρ.val+1, by omega⟩ qNew QNew B' C'
  dsimp only [is_positive_partial_rope_v2]
  refine ⟨hsetting, ?_, hB'.trans hB, hC'.trans hC, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hz : (0 : Fin (ρ.val+1+1)) = (0 : Fin (ρ.val+1)).castSucc := rfl
    rw [hz, qOld]
    exact hfirst
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.succ_last, qLast] using (show q' ∈ Cstar \ C' from ⟨hC hq'.1, hq'.2⟩)
    · simpa only [← Fin.castSucc_succ, qOld] using
        (show q j.succ ∈ Cstar \ C' from ⟨(hanchors j).1, fun hx => (hanchors j).2 (hC' hx)⟩)
  · intro i h
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [QNew, Fin.lastCases_last, Walk.isPath_copy, chain_v2_copy_toSubgraph] using
        ⟨(hRdata h).1, (hRdata h).2.1⟩
    · simpa only [QNew, Fin.lastCases_castSucc, Walk.isPath_copy, chain_v2_copy_toSubgraph] using hQ j h
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · constructor
      · simpa only [QNew, Fin.lastCases_last, Walk.length_copy] using hodd
      · rcases hparity with hp | hp
        · exact Or.inl (by simpa only [QNew, Fin.lastCases_last, Walk.length_copy] using hp)
        · apply Or.inr
          simp only [QNew, Fin.lastCases_last, hp]
    · constructor
      · simpa only [QNew, Fin.lastCases_castSucc, Walk.length_copy] using (hQpar j).1
      · rcases (hQpar j).2 with hp | hp
        · exact Or.inl (by simpa only [QNew, Fin.lastCases_castSucc, Walk.length_copy] using hp)
        · apply Or.inr
          simp only [QNew, Fin.lastCases_castSucc, hp]
  · intro choice
    obtain ⟨P, hp, hind, heq⟩ := hselect (fun i => choice i.castSucc)
    have hPsupport : ∀ x ∈ P.support, ∃ i h, x ∈ (Q i h).support := by
      intro x hx
      have hv := P.mem_verts_toSubgraph.mpr hx
      rw [heq, Subgraph.verts_iSup] at hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      exact ⟨i, choice i.castSucc, (Q i (choice i.castSucc)).mem_verts_toSubgraph.mp hi⟩
    let r := R (choice (Fin.last ρ.val))
    have hr := hRdata (choice (Fin.last ρ.val))
    have hs := hsep r (hRmem (choice (Fin.last ρ.val)))
    have hinter : ∀ x ∈ P.support, x ∈ r.support → x = q (Fin.last ρ.val) :=
      fun x hx hxr => hs.1 x (hPsupport x hx) hxr
    have hcross : ∀ x ∈ P.support, x ≠ q (Fin.last ρ.val) →
        ∀ y ∈ r.support, y ≠ q (Fin.last ρ.val) → ¬ G.Adj x y :=
      fun x hx hne y hy hyne => hs.2 x (hPsupport x hx) hne y hy hyne
    refine ⟨(P.append r).copy rfl qLast.symm, ?_, ?_, ?_⟩
    · exact (Walk.isPath_copy _ _ _).mpr (chain_v2_append_isPath P r hp hr.1 hinter)
    · rw [chain_v2_copy_toSubgraph]
      exact chain_v2_append_isInduced P r hind hr.2.1 hcross
    · rw [chain_v2_copy_toSubgraph, chain_v2_fin_iSup_split, Walk.toSubgraph_append, heq]
      simp only [QNew, Fin.lastCases_castSucc, Fin.lastCases_last, chain_v2_copy_toSubgraph, r]
  · rw [qLast]
    exact ⟨hcover, hconn⟩
  · constructor
    · rintro c hc x ⟨⟨i, h, hx⟩, hne⟩
      have hneq : x ≠ q' := by simpa only [qLast, Set.mem_singleton_iff] using hne
      revert hx
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hx
        exact (hRdata h).2.2.2.2.2 c hc x (by rwa [QLast] at hx) hneq
      · intro hx
        rw [QOld] at hx
        by_cases he : x = q (Fin.last ρ.val)
        · subst x
          exact (hRdata 0).2.2.2.2.2 c hc _ (R 0).start_mem_support hneq
        · exact hP2.1 c (hC' hc) x ⟨⟨j, h, hx⟩, he⟩
    · intro i x hx
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [qOld] using hdist x (by simpa only [qLast] using hx)
      · exact (by simpa only [qOld] using hP2.2 j x (Or.inl (hretained (by simpa only [qLast] using hx))))
  · intro i j hij
    revert i
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro i hij
      revert hij
      refine Fin.lastCases ?_ (fun k => ?_) i
      · intro hij
        exact (lt_irrefl _ hij).elim
      · intro hij
        rw [qOld, qLast]
        refine Fin.lastCases ?_ (fun l => ?_) k
        · exact hdist q' (Or.inr rfl)
        · exact hP2.2 l q' (Or.inl hq'.1)
    · intro i hij
      revert hij
      refine Fin.lastCases ?_ (fun l => ?_) i
      · intro hij
        have := Fin.isLt k
        have hv : ρ.val+1 < k.val := hij
        omega
      · intro hij
        simpa only [qOld] using hP3 l k hij
  · intro i h b hb x hx
    revert hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hx
      exact (hRdata h).2.2.2.1 b hb x (by simpa only [QLast, Set.mem_ofPred_eq] using hx.1)
        (by simpa only [Fin.succ_last, qLast] using hx.2)
    · intro hx
      exact hP4 j h b (hB' hb) x ⟨by simpa only [QOld] using hx.1,
        by simpa only [← Fin.castSucc_succ, qOld] using hx.2⟩
  · intro i h x hx
    revert hx
    refine Fin.lastCases ?_ (fun j => ?_) i
    · intro hx
      rw [QLast] at hx
      rcases (hRdata h).2.2.2.2.1 x hx with (hc | hl) | hb
      · exact Or.inl (Or.inl (hC hc))
      · exact Or.inl (Or.inl (hl ▸ hlastC.1))
      · exact Or.inr ⟨hB hb.1.1, by simpa only [Fin.succ_last, qLast] using hb.1.2⟩
    · intro hx
      have := hP5 j h (by simpa only [QOld] using hx)
      simpa only [← Fin.castSucc_succ, qOld] using this
  · constructor
    · rintro x ⟨⟨i, h, hx⟩, _hne⟩
      have hlastavoid : q (Fin.last ρ.val) ∉ B' ∪ C' := by
        rintro (hb | hc)
        · exact hlastB' hb
        · exact hlastC.2 (hC' hc)
      revert hx
      refine Fin.lastCases ?_ (fun j => ?_) i
      · intro hx
        rw [QLast] at hx
        rcases (hRdata h).2.2.1 x hx with (hc | hb) | hl
        · rintro (hb | hc')
          · exact Set.disjoint_left.mp hBC (hB' hb) hc.1
          · exact hc.2 hc'
        · rintro (hb' | hc)
          · exact hb.2 hb'
          · exact Set.disjoint_left.mp hBC hb.1 (hC' hc)
        · exact hl ▸ hlastavoid
      · intro hx
        rw [QOld] at hx
        by_cases hl : x = q (Fin.last ρ.val)
        · exact hl ▸ hlastavoid
        · have ha := hP6.1 x ⟨⟨j, h, hx⟩, hl⟩
          rintro (hb | hc)
          · exact ha (Or.inl (hB' hb))
          · exact ha (Or.inr (hC' hc))
    · rw [qLast]
      intro hb
      exact Set.disjoint_left.mp hBC (hB' hb) hq'.1

end TPerfect.Internal
end
