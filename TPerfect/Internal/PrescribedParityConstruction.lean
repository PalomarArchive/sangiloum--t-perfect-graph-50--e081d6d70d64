/- Copyright (c) 2026. All rights reserved. -/
module
public import TPerfect.Extension
public import TPerfect.Potential
public import TPerfect.Internal.PrescribedInitialRoute
public import TPerfect.Internal.PrescribedRetainedConnector
public import TPerfect.Internal.GradingRouteConcat
import TPerfect.Internal.GradingListingFacts
import TPerfect.Internal.GradingPlainKeyedFacts
/-! Prescribed parity: construction of both branches and verification of the
literal extension conditions, the source manuscript. -/

public section
namespace TPerfect.Internal.PrescribedParity
open TPerfect SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem parity_flip (n δ : ℕ) (hδ : δ ∈ ({0,1} : Set ℕ)) (h : n % 2 ≠ δ) :
    (n + 1) % 2 = δ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδ
  omega

theorem retained_subset (B C : Set V) (q : V) (hs : is_extension_setting G B C q)
    (L : GradingListing G C q hs.2.2.2)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) :
    gradingRetainedCover G B C q hs L z ⊆ B := by
  classical
  unfold gradingRetainedCover
  split <;> exact fun _ h => h.1

theorem covers_restrict {B X Y : Set V} (hc : covers G B X) (hYX : Y ⊆ X) :
    covers G B Y := ⟨hc.1.mono_right hYX, fun y hy => hc.2 y (hYX hy)⟩

theorem ball_mono {a : V} {r s : ℕ} (hrs : r ≤ s) :
    closedBall G a r ⊆ closedBall G a s := by
  intro x hx
  exact hx.trans (ENat.natCast_le_natCast.mpr hrs)

theorem ball_move {a b : V} (hab : G.Adj a b) (r : ℕ) :
    closedBall G a r ⊆ closedBall G b (r + 1) := by
  intro x hx
  change G.edist b x ≤ ((r + 1 : ℕ) : ℕ∞)
  calc
    G.edist b x ≤ G.edist b a + G.edist a x := G.edist_triangle
    _ ≤ 1 + (r : ℕ∞) := add_le_add (le_of_eq (G.edist_eq_one_iff_adj.mpr hab.symm)) hx
    _ = ((r + 1 : ℕ) : ℕ∞) := by simp only [ENat.natCast_add, ENat.natCast_one]; exact add_comm _ _

theorem neighbor_two {a b x : V} (hab : G.Adj a b) (hax : G.Adj a x) :
    x ∈ closedBall G b 2 := by
  exact ball_move hab 1 (le_of_eq (G.edist_eq_one_iff_adj.mpr hax))

theorem potential_mono {D C : Set V} {a : V}
    (hD : D ⊆ C \ closedBall G a 5) :
    (G.induce D).chromaticNumber ≤ potential G C a :=
  SimpleGraph.chromaticNumber_mono_of_hom (G.induceHomOfLE hD).toHom

theorem far_move {D : Set V} {a b : V} (hab : G.Adj a b)
    (hfar : Disjoint D (closedBall G a 6)) :
    Disjoint D (closedBall G b 5) := by
  apply Set.disjoint_left.mpr
  intro x hxD hxB
  exact Set.disjoint_left.mp hfar hxD (ball_move hab.symm 5 hxB)

omit [Fintype V] in
theorem concat_path {q a w : V} {X : Set V} (R : G.Walk q a)
    (hp : R.IsPath) (hi : R.toSubgraph.IsInduced) (hw : w ∈ X)
    (hdis : {x | x ∈ R.support} ∩ X = ∅)
    (ha : ∀ x ∈ X, ∀ v ∈ ({x | x ∈ R.support} \ {a}), ¬ G.Adj x v)
    (haw : G.Adj a w) :
    (R.concat haw).IsPath ∧ (R.concat haw).toSubgraph.IsInduced := by
  refine TPerfect.Internal.isPath_and_isInduced_concat_of_no_chord R hp hi ?_ haw ?_
  · intro hm
    have h : w ∈ {x | x ∈ R.support} ∩ X := ⟨hm, hw⟩
    rw [hdis] at h
    exact h
  · intro x hx hxw
    by_contra hxa
    exact ha w hw x ⟨hx, hxa⟩ hxw.symm

omit [Fintype V] in
theorem conn_first {X0 : Set V} {a w : V} (hc : (G.induce X0).Connected)
    (hw : w ∈ X0) (haw : G.Adj a w) : (G.induce (X0 ∪ {a})).Connected :=
  G.connected_induce_union hc.preconnected Preconnected.of_subsingleton
    hw (Set.mem_singleton a) haw.symm

omit [Fintype V] in
theorem conn_second {X0 : Set V} {w : V} (hc : (G.induce X0).Connected)
    (hw : w ∈ X0) : (G.induce ((X0 \ {w}) ∪ {w})).Connected := by
  have hset : (X0 \ {w}) ∪ {w} = X0 := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (h | rfl)
      · exact h.1
      · exact hw
    · intro hx
      by_cases h : x = w
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
  rw [hset]
  exact hc

theorem e2_second {B : Set V} {q a w : V} (R : G.Walk q a) (haw : G.Adj a w)
    (ha : ∀ b ∈ B, ∀ x ∈ ({x | x ∈ R.support} \ closedBall G a 2), ¬ G.Adj b x) :
    ∀ b ∈ B, ∀ x ∈ (R.concat haw).support, x ∉ closedBall G w 3 → ¬ G.Adj b x := by
  intro b hb x hx hfar
  have hx' : x ∈ R.support ∨ x = w := by
    simpa only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] using hx
  rcases hx' with hx | rfl
  · exact ha b hb x ⟨hx, fun h => hfar (ball_move haw 2 h)⟩
  · exact (hfar (by simp [closedBall])).elim

omit [Fintype V] in
theorem e4_second {X0 X : Set V} {q a w : V} (R : G.Walk q a)
    (haw : G.Adj a w) (hX0 : X0 ⊆ X)
    (ha : ∀ x ∈ X, ∀ v ∈ ({x | x ∈ R.support} \ {a}), ¬ G.Adj x v)
    (hone : ∀ x ∈ X0, G.Adj a x → x = w) :
    ∀ c ∈ X0 \ {w}, ∀ v ∈ (R.concat haw).support, v ≠ w → ¬ G.Adj c v := by
  intro c hc v hv hvw hcv
  have hv' : v ∈ R.support ∨ v = w := by
    simpa only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] using hv
  rcases hv' with hv | rfl
  · by_cases hva : v = a
    · subst v
      exact hc.2 (hone c hc.1 hcv.symm)
    · exact ha c (hX0 hc.1) v ⟨hv, hva⟩ hcv
  · exact hvw rfl

omit [Fintype V] in
theorem branch_sets {X0 X C D : Set V} {a w : V} (hX0 : X0 ⊆ X)
    (hXC : X ⊆ C) (haC : a ∈ C) (ha0 : a ∉ X0)
    (hw : w ∈ X0) (hD : D ⊆ X0) (hwD : w ∉ D) :
    X0 ⊆ C ∧ a ∈ C \ X0 ∧ (X0 \ {w}) ⊆ C ∧ w ∈ C \ (X0 \ {w}) ∧
    D ⊆ X0 \ {w} := by
  refine ⟨hX0.trans hXC, ⟨haC, ha0⟩, fun x hx => hXC (hX0 hx.1),
    ⟨hXC (hX0 hw), ?_⟩, ?_⟩
  · exact fun h => h.2 rfl
  · intro d hd
    exact ⟨hD hd, fun hdw => hwD (hdw ▸ hd)⟩



open TPerfect SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem permitted_old {B Bz C Cp X : Set V} {q a : V} (R : G.Walk q a)
    (hCp : Cp ⊆ X) (hdis : {x | x ∈ R.support} ∩ X = ∅)
    (hloc : {x | x ∈ R.support} \ (C ∪ {q}) ⊆ B \ Bz) :
    ∀ v ∈ R.support, v ∈ (C \ Cp) ∪ (B \ Bz) ∪ {q} := by
  intro v hv
  have hn : v ∉ Cp := by
    intro h
    have h' : v ∈ {x | x ∈ R.support} ∩ X := ⟨hv, hCp h⟩
    rw [hdis] at h'
    exact h'
  by_cases hCq : v ∈ C ∪ {q}
  · rcases hCq with hc | hq
    · exact Or.inl (Or.inl ⟨hc, hn⟩)
    · exact Or.inr hq
  · exact Or.inl (Or.inr (hloc ⟨hv, hCq⟩))

omit [Fintype V] in
theorem permitted_concat {B Bz C Cp : Set V} {q a w : V} (R : G.Walk q a)
    (haw : G.Adj a w) (hw : w ∈ C \ Cp)
    (hp : ∀ v ∈ R.support, v ∈ (C \ Cp) ∪ (B \ Bz) ∪ {q}) :
    ∀ v ∈ (R.concat haw).support, v ∈ (C \ Cp) ∪ (B \ Bz) ∪ {q} := by
  intro v hv
  have hv' : v ∈ R.support ∨ v = w := by
    simpa only [Walk.support_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] using hv
  rcases hv' with hv | rfl
  · exact hp v hv
  · exact Or.inl (Or.inl hw)

theorem location_plain {B C S : Set V} {q qp : V}
    (hloc : S \ (C ∪ {q}) = ∅) :
    S ⊆ C ∪ {q} ∪ ((B ∩ closedBall G qp 2) \ closedBall G q 4) := by
  intro v hv
  by_cases h : v ∈ C ∪ {q}
  · exact Or.inl h
  · have h' : v ∈ S \ (C ∪ {q}) := ⟨hv, h⟩
    rw [hloc] at h'
    exact h'.elim

theorem location_keyed {B C S : Set V} {q qp b : V}
    (hloc : S \ (C ∪ {q}) = {b}) (hb : b ∈ B)
    (hball : b ∈ closedBall G qp 2) (hfar : b ∉ closedBall G q 4) :
    S ⊆ C ∪ {q} ∪ ((B ∩ closedBall G qp 2) \ closedBall G q 4) := by
  intro v hv
  by_cases h : v ∈ C ∪ {q}
  · exact Or.inl h
  · have h' : v ∈ S \ (C ∪ {q}) := ⟨hv, h⟩
    rw [hloc] at h'
    have he : v = b := h'
    subst v
    exact Or.inr ⟨⟨hb, hball⟩, hfar⟩

omit [Fintype V] in
theorem singleton_card {q a : V} (R : G.Walk q a) :
    ({R} : Finset (G.Walk q a)).card = 1 := by
  classical
  exact Finset.card_singleton R

theorem e5_branch_containment {Cp X C : Set V} {q qp : V}
    (hCp : Cp ⊆ X) (hX : X ⊆ C \ closedBall G q 5)
    (hqp : qp ∈ C \ closedBall G q 5) :
    ∀ v ∈ Cp ∪ {qp}, (6 : ℕ∞) ≤ G.edist q v := by
  intro v hv
  have hfar : v ∈ C \ closedBall G q 5 := by
    rcases hv with hv | hv
    · exact hX (hCp hv)
    · have he : v = qp := hv
      exact he ▸ hqp
  have h : (5 : ℕ∞) < G.edist q v := lt_of_not_ge hfar.2
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top 5)).mpr h


end TPerfect.Internal.PrescribedParity

namespace TPerfect.Internal
open TPerfect SimpleGraph PrescribedParity

/-- The full prescribed-parity construction, with the original setting and
potential as its only mathematical inputs (the source manuscript). -/
theorem prescribed_parity_construction {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : ℤ) (hc : 2 ≤ c) (δ : ℕ) (hδ : δ ∈ ({0, 1} : Set ℕ))
    (B C : Set V) (q : V)
    (hsetting : is_extension_setting G B C q)
    (hpotential : ((c + 1).toNat : ℕ∞) ≤ potential G C q) :
    ∃ (B' C' : Set V) (q' : V) (Q : G.Walk q q'),
      is_extension G B C q B' C' q' {Q} ∧
      Q.length % 2 = δ ∧ (c.toNat : ℕ∞) ≤ potential G C' q' := by
  classical
  obtain ⟨L⟩ := nonempty_grading_listing G C q hsetting.2.2.2
  obtain ⟨H, z₀, qhat, K, A, P, hX, hzX, hneighbor, _,
    ⟨D, hDX, hfar, hD, hchi⟩, hlater, hp, hi, hcover, hanti, hball,
    hdis, hplain, hkeyed, hqB⟩ :=
    prescribed_initial_route G c hc B C q hsetting hpotential L
  let X := (Subtype.val ∘ Subtype.val) '' K.supp
  let z : {z : V // z ∈ C ∧ 5 < G.edist q z} :=
    ⟨qhat.val.val.val, qhat.val.val.property.1, lt_of_not_ge qhat.val.val.property.2⟩
  let R := gradingRoute G B C q hsetting L A P z
  let Bz := gradingRetainedCover G B C q hsetting L z
  have hXF : X ⊆ C \ closedBall G q 5 := by
    intro x hx
    obtain ⟨v, hv, _⟩ := hlater hx
    exact hv ▸ ⟨v.property.1, not_le_of_gt v.property.2⟩
  have hXC : X ⊆ C := fun x hx => (hXF hx).1
  obtain ⟨d, p, _, _, _, hD0, h0X, h0conn, hz0,
    w, _, hw0, hzw, hone, hwD⟩ :=
    prescribed_retained_connector G X D z.val hX hzX hneighbor hDX hD hfar
  let T := p.map (Embedding.induce (X ∪ {z.val})).toHom
  let X0 := D ∪ ({x | x ∈ T.support} \ {z.val})
  have hsets := branch_sets h0X hXC z.property.1 hz0 hw0 hD0 hwD
  have hBz : Bz ⊆ B := retained_subset B C q hsetting L z
  have hloc : {v | v ∈ R.support} \ (C ∪ {q}) ⊆ B \ Bz := by
    rcases plain_or_keyed G B C q hsetting z with hpl | hk
    · rw [hplain hpl]
      exact Set.empty_subset _
    · obtain ⟨he, hb⟩ := hkeyed hk
      rw [he]
      intro v hv
      have hv' : v = keyWitness G B C q hsetting L A z hk := hv
      subst v
      exact ⟨hb.1.2, fun h => hb.2 (Or.inl h)⟩
  have hlocation (a : V) (ha : ∀ b, G.Adj z.val b → b ∈ closedBall G a 2) :
      {v | v ∈ R.support} ⊆ C ∪ {q} ∪ ((B ∩ closedBall G a 2) \ closedBall G q 4) := by
    rcases plain_or_keyed G B C q hsetting z with hpl | hk
    · exact location_plain (hplain hpl)
    · obtain ⟨he, hb⟩ := hkeyed hk
      exact location_keyed he hb.1.2 (ha _ hb.1.1) (fun h => hb.2 (Or.inr h))
  have hzF : z.val ∈ C \ closedBall G q 5 :=
    ⟨z.property.1, not_le_of_gt z.property.2⟩
  by_cases hpar : R.length % 2 = δ
  · refine ⟨Bz, X0, z.val, R, ?_, hpar, ?_⟩
    · refine ⟨hsetting, hBz, hsets.1, hsets.2.1,
        Or.inl (singleton_card R), conn_first h0conn hw0 hzw,
        covers_restrict hcover.2 h0X, e5_branch_containment h0X hXF hzF, hqB, ?_⟩
      intro Q hQ
      have hQR : Q = R := Finset.mem_singleton.mp hQ
      subst Q
      refine ⟨hp, hi, permitted_old R h0X hdis hloc, ?_, ?_, ?_⟩
      · intro b hb v hv hnot
        exact hball b hb v ⟨hv, fun h => hnot (ball_mono (by omega : 2 ≤ 3) h)⟩
      · exact fun v hv => hlocation z.val
          (fun b hb => ball_mono (by omega : 1 ≤ 2)
            (le_of_eq (G.edist_eq_one_iff_adj.mpr hb))) hv
      · exact fun x hx v hv hvz => hanti x (h0X hx) v ⟨hv, hvz⟩
    · apply hchi.trans
      apply potential_mono
      intro x hx
      exact ⟨hD0 hx, fun h => Set.disjoint_left.mp hfar hx
        (ball_mono (by omega : 5 ≤ 6) h)⟩
  · have hCpX : X0 \ {w} ⊆ X := fun x hx => h0X hx.1
    have hpath := concat_path R hp hi (h0X hw0) hdis hanti hzw
    refine ⟨Bz, X0 \ {w}, w, R.concat hzw, ?_, ?_, ?_⟩
    · refine ⟨hsetting, hBz, hsets.2.2.1, hsets.2.2.2.1,
        Or.inl (singleton_card _), conn_second h0conn hw0,
        covers_restrict hcover.2 hCpX,
        e5_branch_containment hCpX hXF (hXF (h0X hw0)), hqB, ?_⟩
      intro Q hQ
      have hQR : Q = R.concat hzw := Finset.mem_singleton.mp hQ
      subst Q
      refine ⟨hpath.1, hpath.2,
        permitted_concat R hzw hsets.2.2.2.1 (permitted_old R hCpX hdis hloc),
        e2_second R hzw hball, ?_, e4_second R hzw h0X hanti hone⟩
      intro v hv
      have hv' : v ∈ R.support ∨ v = w := by
        simpa only [Walk.support_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] using hv
      rcases hv' with hv | rfl
      · exact hlocation w (fun b hb => neighbor_two hzw hb) hv
      · exact Or.inl (Or.inl (hXC (h0X hw0)))
    · rw [Walk.length_concat]
      exact parity_flip R.length δ hδ hpar
    · apply hchi.trans
      apply potential_mono
      intro x hx
      exact ⟨hsets.2.2.2.2 hx, fun h => Set.disjoint_left.mp (far_move hzw hfar) hx h⟩

end TPerfect.Internal
end
