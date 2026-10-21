module
public import TPerfect.TMinor
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import TPerfect.Internal.TContractionFacts
import TPerfect.Internal.WeakMapConnectivity
import Mathlib.Tactic

/-! One actual t-contraction in a connected bipartite attachment carrier. -/
public section
namespace TPerfect.Internal
open SimpleGraph

/-- A color-zero contraction preserves the induced rim, attachment geometry,
and connectivity, and strictly decreases the color-zero class. -/
theorem bipartite_attachment_contract_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R T : Set V) (hdis : Disjoint R T)
    (hwhole : ∀ x, x ∈ R ∨ x ∈ T) (col : (G.induce T).Coloring (Fin 2))
    (hc : (G.induce T).Connected)
    (hanti : ∀ z : T, col z = 0 → ∀ r ∈ R, ¬ G.Adj z.val r)
    (v : T) (hv : col v = 0) :
    ∃ hs : G.IsIndepSet (G.neighborSet v.val),
      let H := tContraction G v.val hs
      ∃ (T' : Set (Quotient (closedStarSetoid G v.val)))
        (col' : (H.induce T').Coloring (Fin 2)) (e : G.induce R ↪g H),
        is_t_minor G H ∧
        (∀ r : R, e r = Quotient.mk _ r.val) ∧
        T' = Quotient.mk (closedStarSetoid G v.val) '' T ∧
        (H.induce T').Connected ∧ Disjoint (Set.range e) T' ∧
        (∀ z, z ∈ Set.range e ∨ z ∈ T') ∧
        (∀ z : T', col' z = 0 → ∀ r : R, ¬ H.Adj z.val (e r)) ∧
        (∀ r : R, (∃ z : T, col z = 1 ∧ G.Adj z.val r.val) →
          ∃ z : T', col' z = 1 ∧ H.Adj z.val (e r)) ∧
        Nat.card {z : T' // col' z = 0} < Nat.card {z : T // col z = 0} := by
  classical
  have hvR : v.val ∉ R := fun h => Set.disjoint_left.mp hdis h v.property
  have hnT : ∀ x, G.Adj v.val x → x ∈ T := by
    intro x hx
    exact (hwhole x).resolve_left (fun hr => hanti v hv x hr hx)
  have hncol : ∀ x (hx : G.Adj v.val x), col ⟨x, hnT x hx⟩ = 1 := by
    intro x hx
    have hn := col.valid (show (G.induce T).Adj v ⟨x, hnT x hx⟩ from hx)
    rw [hv] at hn
    have hlt := (col ⟨x, hnT x hx⟩).isLt
    apply Fin.ext
    have hne : (col ⟨x, hnT x hx⟩).val ≠ 0 := fun he => hn (Fin.ext he.symm)
    omega
  have hstable : G.IsIndepSet (G.neighborSet v.val) := by
    rw [G.isIndepSet_iff]
    intro x hx y hy _ hxy
    exact col.valid (show (G.induce T).Adj ⟨x, hnT x hx⟩ ⟨y, hnT y hy⟩ from hxy)
      ((hncol x hx).trans (hncol y hy).symm)
  refine ⟨hstable, ?_⟩
  let H := tContraction G v.val hstable
  let mk : V → Quotient (closedStarSetoid G v.val) := Quotient.mk _
  let T' : Set (Quotient (closedStarSetoid G v.val)) := mk '' T
  have hstarT : ∀ x, x = v.val ∨ G.Adj v.val x → x ∈ T := by
    intro x hx
    rcases hx with rfl | hx
    · exact v.property
    · exact hnT x hx
  have hreprT : ∀ x, mk x ∈ T' → x ∈ T := by
    rintro x ⟨y, hy, he⟩
    rcases (Quotient.exact he : y = x ∨
      ((y = v.val ∨ G.Adj v.val y) ∧ (x = v.val ∨ G.Adj v.val x))) with he | hh
    · exact he ▸ hy
    · exact hstarT x hh.2
  have hrout : ∀ r : R, r.val ≠ v.val ∧ ¬ G.Adj v.val r.val := by
    intro r
    exact ⟨fun he => hvR (he ▸ r.property), hanti v hv r.val r.property⟩
  let e : G.induce R ↪g H :=
    { toFun := fun r => mk r.val
      inj' := by
        intro r s he
        exact Subtype.ext ((closed_star_mk_eq_outside_iff G v.val s.val
          (hrout s).1 (hrout s).2 r.val).mp he)
      map_rel_iff' := by
        intro r s
        exact tContraction_adj_outside_iff G v.val hstable r.val s.val
          (hrout r).1 (hrout r).2 (hrout s).1 (hrout s).2 }
  let f : V → Fin 2 := fun x => if hx : x ∈ T then if x = v.val then 1 else col ⟨x, hx⟩ else 1
  have fstar : ∀ x, x = v.val ∨ G.Adj v.val x → f x = 1 := by
    intro x hx
    have ht := hstarT x hx
    dsimp only [f]
    rw [dite_eq_left ht]
    rcases hx with rfl | hx
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right hx.ne.symm]
      exact hncol x hx
  have frel : ∀ x y, (closedStarSetoid G v.val).r x y → f x = f y := by
    intro x y h
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · exact (fstar x hx).trans (fstar y hy).symm
  let cf : Quotient (closedStarSetoid G v.val) → Fin 2 := Quotient.lift f frel
  have cfmk (x : V) : cf (mk x) = f x := rfl
  have fzero (z : T) : f z.val = 0 ↔ z.val ≠ v.val ∧ col z = 0 := by
    dsimp only [f]
    rw [dite_eq_left z.property]
    by_cases he : z.val = v.val
    · simp [he]
    · rw [ite_eq_right he]
      simp only [he, ne_eq, not_false_eq_true, true_and]
  have fone (z : T) (hz : col z = 1) : f z.val = 1 := by
    dsimp only [f]
    rw [dite_eq_left z.property]
    split_ifs <;> simp only [hz]
  have fproper : ∀ a b : T, H.Adj (mk a.val) (mk b.val) → f a.val ≠ f b.val := by
    intro a b hab he
    obtain ⟨hne, x, y, hxa, hyb, hxy⟩ := hab
    have hxT : x ∈ T := by
      apply hreprT x
      change Quotient.mk (closedStarSetoid G v.val) x ∈ T'
      rw [hxa]
      exact ⟨a.val, a.property, rfl⟩
    have hyT : y ∈ T := by
      apply hreprT y
      change Quotient.mk (closedStarSetoid G v.val) y ∈ T'
      rw [hyb]
      exact ⟨b.val, b.property, rfl⟩
    have hfx : f x = f a.val := congrArg cf hxa
    have hfy : f y = f b.val := congrArg cf hyb
    have hfv : f x = f y := hfx.trans (he.trans hfy.symm)
    have hxv : x ≠ v.val := by
      intro hh
      have hvy : mk y = mk v.val := (closed_star_mk_eq_hub_iff G v.val y).mpr (Or.inr (hh ▸ hxy))
      exact hne (hxa.symm.trans ((congrArg mk hh).trans (hvy.symm.trans hyb)))
    have hyv : y ≠ v.val := by
      intro hh
      have hvx : mk x = mk v.val := (closed_star_mk_eq_hub_iff G v.val x).mpr (Or.inr (hh ▸ hxy.symm))
      exact hne (hxa.symm.trans (hvx.trans ((congrArg mk hh).symm.trans hyb)))
    have hfcx : f x = col ⟨x, hxT⟩ := by simp only [f, dite_eq_left hxT, ite_eq_right hxv]
    have hfcy : f y = col ⟨y, hyT⟩ := by simp only [f, dite_eq_left hyT, ite_eq_right hyv]
    exact col.valid (show (G.induce T).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ from hxy)
      (hfcx.symm.trans (hfv.trans hfcy))
  let col' : (H.induce T').Coloring (Fin 2) := Coloring.mk (fun z => cf z.val) (by
    intro a b hab
    obtain ⟨x, hx, hxa⟩ := a.property
    obtain ⟨y, hy, hyb⟩ := b.property
    have habH : H.Adj a.val b.val := hab
    have hxy : H.Adj (mk x) (mk y) := by rw [hxa, hyb]; exact habH
    have hh := fproper ⟨x, hx⟩ ⟨y, hy⟩ hxy
    change cf a.val ≠ cf b.val
    rw [← hxa, ← hyb]
    exact hh)
  have hcolor (z : T) : col' ⟨mk z.val, ⟨z.val, z.property, rfl⟩⟩ = f z.val := rfl
  let proj : T → T' := fun z => ⟨mk z.val, ⟨z.val, z.property, rfl⟩⟩
  have hsurj : Function.Surjective proj := by
    rintro ⟨a, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hc' : (H.induce T').Connected := connected_of_surjective_adj_eq_or_adj
    (G.induce T) (H.induce T') hc proj hsurj (by
      intro x y hxy
      by_cases he : mk x.val = mk y.val
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr ⟨he, x.val, y.val, rfl, rfl, hxy⟩)
  have hdis' : Disjoint (Set.range e) T' := by
    rw [Set.disjoint_left]
    rintro z ⟨r, rfl⟩ hz
    exact Set.disjoint_left.mp hdis r.property (hreprT r.val hz)
  have hall : ∀ z, z ∈ Set.range e ∨ z ∈ T' := by
    intro z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    rcases hwhole x with hx | hx
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  have hanti' : ∀ z : T', col' z = 0 → ∀ r : R, ¬ H.Adj z.val (e r) := by
    intro z hz r hadj
    obtain ⟨x, hx, hxz⟩ := z.property
    have hxzero : f x = 0 := by
      change cf z.val = 0 at hz
      rw [← hxz] at hz
      exact hz
    obtain ⟨hxv, hxc⟩ := (fzero ⟨x, hx⟩).mp hxzero
    have hvx : ¬ G.Adj v.val x := by
      intro h
      have hh := fstar x (Or.inr h)
      rw [hxzero] at hh
      norm_num at hh
    have hax : G.Adj x r.val :=
      (tContraction_adj_outside_iff G v.val hstable x r.val hxv hvx (hrout r).1 (hrout r).2).mp
        (by change H.Adj (mk x) (mk r.val); rw [hxz]; exact hadj)
    exact hanti ⟨x, hx⟩ hxc r.val r.property hax
  have hspoke : ∀ r : R, (∃ z : T, col z = 1 ∧ G.Adj z.val r.val) →
      ∃ z : T', col' z = 1 ∧ H.Adj z.val (e r) := by
    rintro r ⟨z, hz, hzr⟩
    refine ⟨proj z, fone z hz, ?_⟩
    refine ⟨?_, z.val, r.val, rfl, rfl, hzr⟩
    intro he
    have hzr' := (closed_star_mk_eq_outside_iff G v.val r.val (hrout r).1 (hrout r).2 z.val).mp he
    exact Set.disjoint_left.mp hdis (hzr' ▸ r.property) z.property
  let Z := {z : T // col z = 0}
  let Zminus := {z : Z // z.val.val ≠ v.val}
  let Z' := {z : T' // col' z = 0}
  let g : Zminus → Z' := fun z => ⟨proj z.val.val, (fzero z.val.val).mpr ⟨z.property, z.val.property⟩⟩
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, hx, hxz⟩ := z.val.property
    have hf0 : f x = 0 := by
      have hh : cf z.val.val = 0 := z.property
      rw [← hxz] at hh
      exact hh
    obtain ⟨hxv, hxc⟩ := (fzero ⟨x, hx⟩).mp hf0
    refine ⟨⟨⟨⟨x, hx⟩, hxc⟩, hxv⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hxz)
  have hcard : Nat.card Z' < Nat.card Z := by
    let : Fintype Z := Fintype.ofFinite Z
    let : Fintype Zminus := Fintype.ofFinite Zminus
    let : Fintype Z' := Fintype.ofFinite Z'
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_surjective g hg).trans_lt
      (Fintype.card_subtype_lt (x := (⟨v, hv⟩ : Z)) (by simp))
  exact ⟨T', col', e, is_t_minor.contract (is_t_minor.refl G) v.val hstable,
    (fun _ => rfl), rfl, hc', hdis', hall, hanti', hspoke, hcard⟩

end TPerfect.Internal
end
