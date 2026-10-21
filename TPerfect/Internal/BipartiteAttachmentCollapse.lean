module
public import TPerfect.TMinor
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import TPerfect.Internal.BipartiteAttachmentContraction
import TPerfect.Internal.TMinorTransitivity
import Mathlib.Tactic

/-! Iterated actual t-contractions collapse a connected bipartite attachment to one hub. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem bipartite_attachment_collapse_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (R T : Set V)
      (_hdis : Disjoint R T) (_hwhole : ∀ x, x ∈ R ∨ x ∈ T)
      (col : (G.induce T).Coloring (Fin 2)) (_hc : (G.induce T).Connected)
      (_hanti : ∀ z : T, col z = 0 → ∀ r ∈ R, ¬ G.Adj z.val r),
      Nat.card {z : T // col z = 0} ≤ n →
      ∃ (W : Type u) (instW : Fintype W), letI := instW
        ∃ (H : SimpleGraph W) (e : G.induce R ↪g H) (hub : W),
          is_t_minor G H ∧ hub ∉ Set.range e ∧
          (∀ w, w ∈ Set.range e ∨ w = hub) ∧
          ∀ r : R, (∃ z : T, col z = 1 ∧ G.Adj z.val r.val) → H.Adj hub (e r) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V instV G R T hdis hwhole col hc hanti hn
    by_cases hex : ∃ v : T, col v = 0
    · obtain ⟨v, hv⟩ := hex
      obtain ⟨hs, T', col', e0, hm0, he0, hT', hc', hd', hall, ha', hsp, hdec⟩ :=
        bipartite_attachment_contract_step G R T hdis hwhole col hc hanti v hv
      let H0 := tContraction G v.val hs
      let R' : Set (Quotient (closedStarSetoid G v.val)) := Set.range e0
      let : Fintype (Quotient (closedStarSetoid G v.val)) := Fintype.ofFinite _
      have haR : ∀ z : T', col' z = 0 → ∀ r ∈ R', ¬ H0.Adj z.val r := by
        rintro z hz r ⟨s, rfl⟩
        exact ha' z hz s
      have hlt : Nat.card {z : T' // col' z = 0} < n := hdec.trans_le hn
      obtain ⟨W, instW, H, e1, hub, hm1, hhub, hwholeH, hspH⟩ :=
        ih (Nat.card {z : T' // col' z = 0}) hlt H0 R' T' hd' hall col' hc' haR le_rfl
      let : Fintype W := instW
      let j : G.induce R ↪g H0.induce R' :=
        { toFun := fun r => ⟨e0 r, ⟨r, rfl⟩⟩
          inj' := by
            intro r s he
            exact e0.injective (congrArg Subtype.val he)
          map_rel_iff' := by
            intro r s
            exact e0.map_adj_iff }
      have hj : Function.Surjective j := by
        rintro ⟨w, r, hr⟩
        exact ⟨r, Subtype.ext hr⟩
      let e : G.induce R ↪g H := e1.comp j
      refine ⟨W, instW, H, e, hub, t_minor_trans hm0 hm1, ?_, ?_, ?_⟩
      · rintro ⟨r, hr⟩
        exact hhub ⟨j r, hr⟩
      · intro w
        rcases hwholeH w with ⟨r, hr⟩ | he
        · obtain ⟨s, rfl⟩ := hj r
          exact Or.inl ⟨s, hr⟩
        · exact Or.inr he
      · intro r hr
        exact hspH (j r) (hsp r hr)
    · have hc1 : ∀ z : T, col z = 1 := by
        intro z
        have hne : col z ≠ 0 := fun hz => hex ⟨z, hz⟩
        apply Fin.ext
        have hh : (col z).val ≠ 0 := fun hz => hne (Fin.ext hz)
        have hh' := (col z).isLt
        omega
      have hno : ∀ a b : T, ¬ (G.induce T).Adj a b := by
        intro a b hab
        exact col.valid hab ((hc1 a).trans (hc1 b).symm)
      obtain ⟨z0⟩ := hc.nonempty
      have hsingle : ∀ z : T, z = z0 := by
        intro z
        obtain ⟨p⟩ := hc z z0
        cases p with
        | nil => rfl
        | cons hadj p => exact (hno _ _ hadj).elim
      refine ⟨V, instV, G, Embedding.induce R, z0.val, is_t_minor.refl G, ?_, ?_, ?_⟩
      · rintro ⟨r, hr⟩
        exact Set.disjoint_left.mp hdis (hr ▸ r.property) z0.property
      · intro w
        rcases hwhole w with hr | ht
        · exact Or.inl ⟨⟨w, hr⟩, rfl⟩
        · exact Or.inr (congrArg Subtype.val (hsingle ⟨w, ht⟩))
      · rintro r ⟨z, _, hz⟩
        have he : z.val = z0.val := congrArg Subtype.val (hsingle z)
        exact he ▸ hz

/-- Collapse a connected bipartite attachment carrier to one actual hub by a
finite sequence of t-contractions, preserving the induced rim and every spoke. -/
theorem bipartite_attachment_collapse {V : Type u} [Fintype V]
    (G : SimpleGraph V) (R T : Set V) (hdis : Disjoint R T)
    (hwhole : ∀ x, x ∈ R ∨ x ∈ T) (col : (G.induce T).Coloring (Fin 2))
    (hc : (G.induce T).Connected)
    (hanti : ∀ z : T, col z = 0 → ∀ r ∈ R, ¬ G.Adj z.val r) :
    ∃ (W : Type u) (instW : Fintype W), letI := instW
      ∃ (H : SimpleGraph W) (e : G.induce R ↪g H) (hub : W),
        is_t_minor G H ∧ hub ∉ Set.range e ∧
        (∀ w, w ∈ Set.range e ∨ w = hub) ∧
        ∀ r : R, (∃ z : T, col z = 1 ∧ G.Adj z.val r.val) → H.Adj hub (e r) := by
  exact bipartite_attachment_collapse_aux (Nat.card {z : T // col z = 0})
    G R T hdis hwhole col hc hanti le_rfl

end TPerfect.Internal
end
