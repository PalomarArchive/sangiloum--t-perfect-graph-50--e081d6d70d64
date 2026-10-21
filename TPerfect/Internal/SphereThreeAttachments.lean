module
public import TPerfect.OddGirthAtLeast
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric
import TPerfect.Internal.SphereTerminalCarrier
import TPerfect.Internal.SphereBipartiteConnector
import TPerfect.Internal.ConnectedDeleteLeaves
import TPerfect.Internal.OddGirthInduce
import Mathlib.Tactic

/-! Three same-color attachments below a sphere, in an actual connected induced carrier. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem five_two_same_three (f : Fin 5 → Fin 2) :
    ∃ i j k : Fin 5, i.val < j.val ∧ j.val < k.val ∧ f i = f j ∧ f j = f k := by
  exact (by decide : ∀ f : Fin 5 → Fin 2,
    ∃ i j k : Fin 5, i.val < j.val ∧ j.val < k.val ∧ f i = f j ∧ f j = f k) f

/-- Three ordered sphere anchors attach to one color class of a connected
induced graph below the sphere; its other color class has no sphere neighbor. -/
theorem sphere_three_attachments {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ho : OddGirthAtLeast G 7) (u : V) (t : ℕ) (ht : 4 ≤ t)
    (q : Fin 5 → V) (hlevel : ∀ i, G.edist u (q i) = (t : ℕ∞))
    (hfar : ∀ i j, i ≠ j → 6 ≤ G.edist (q i) (q j)) :
    ∃ i j k : Fin 5, i.val < j.val ∧ j.val < k.val ∧ ∃ T : Set V,
      (∀ z ∈ T, G.edist u z < (t : ℕ∞)) ∧ (G.induce T).Connected ∧
      ∃ col : (G.induce T).Coloring (Fin 2),
        (∀ z : T, col z = 0 → ∀ w, G.edist u w = (t : ℕ∞) → ¬ G.Adj z.val w) ∧
        (∃ z : T, col z = 1 ∧ G.Adj z.val (q i)) ∧
        (∃ z : T, col z = 1 ∧ G.Adj z.val (q j)) ∧
        (∃ z : T, col z = 1 ∧ G.Adj z.val (q k)) := by
  classical
  obtain ⟨x, y, hxy, hc, hleaf, hs⟩ := sphere_terminal_carrier G u t ht q hlevel hfar
  let A : Set V := Set.range x ∪ Set.range y ∪
    {z | G.edist u z ≤ ((t - 3 : ℕ) : ℕ∞)}
  let H := G.induce A
  have hxA : ∀ r, x r ∈ A := fun r => Or.inl (Or.inl ⟨r, rfl⟩)
  let xA : Fin 5 → A := fun r => ⟨x r, hxA r⟩
  have hxin : Function.Injective x := by
    intro a b he
    by_contra hab
    have hh := G.edist_triangle (u := q a) (v := x a) (w := q b)
    rw [G.edist_eq_one_iff_adj.mpr (hxy a).2.2.1.symm, he,
      G.edist_eq_one_iff_adj.mpr (hxy b).2.2.1] at hh
    have hh' := (hfar a b hab).trans hh
    norm_num at hh'
  have hxAin : Function.Injective xA := by
    intro a b he
    exact hxin (congrArg Subtype.val he)
  let S : Finset A := Finset.univ.image xA
  have hScard : S.card ≤ 5 := by
    have he : S.card = 5 := by
      rw [Finset.card_image_of_injective _ hxAin]
      simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hSind : H.IsIndepSet (S : Set A) := by
    rw [isIndepSet_iff]
    intro a ha b hb hab hadj
    change a ∈ Finset.univ.image xA at ha
    change b ∈ Finset.univ.image xA at hb
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp ha
    obtain ⟨s, _, hs'⟩ := Finset.mem_image.mp hb
    apply (G.isIndepSet_iff.mp hs) (show a.val ∈ Set.range x from ⟨r, congrArg Subtype.val hr⟩)
      (show b.val ∈ Set.range x from ⟨s, congrArg Subtype.val hs'⟩)
      (fun he => hab (Subtype.ext he)) hadj
  obtain ⟨U, hSU, hcU, hbU⟩ := @sphere_bipartite_connector A (Subtype.fintype (Membership.mem A)) H S hc
    (oddGirthAtLeast_induce G A 7 ho) hSind hScard
  let P := H.induce U
  let xP : Fin 5 → U := fun r => ⟨xA r, hSU (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)⟩
  obtain ⟨c⟩ : Nonempty (P.Coloring (Fin 2)) := hbU
  obtain ⟨i, j, k, hij, hjk, hcij, hcjk⟩ := five_two_same_three (fun r => c (xP r))
  let a : Fin 2 := c (xP i)
  have hchosen : ∀ r, r = i ∨ r = j ∨ r = k → c (xP r) = a := by
    intro r hr
    rcases hr with rfl | rfl | rfl
    · rfl
    · exact hcij.symm
    · exact (hcij.trans hcjk).symm
  let L : Set U := {z | z.val.val ∈ Set.range x ∧ z ≠ xP i ∧ z ≠ xP j ∧ z ≠ xP k}
  have hkeep : ∀ r, r = i ∨ r = j ∨ r = k → xP r ∈ Lᶜ := by
    intro r hr hL
    rcases hr with rfl | rfl | rfl
    · exact hL.2.1 rfl
    · exact hL.2.2.1 rfl
    · exact hL.2.2.2 rfl
  have hLleaf : ∀ z ∈ L, ∀ b d, P.Adj z b → P.Adj z d → b = d := by
    intro z hz b d hzb hzd
    obtain ⟨r, hr⟩ := hz.1
    have hbr : b.val.val = y r := (hleaf r b.val.val b.val.property).mp (hr ▸ hzb)
    have hdr : d.val.val = y r := (hleaf r d.val.val d.val.property).mp (hr ▸ hzd)
    exact Subtype.ext (Subtype.ext (hbr.trans hdr.symm))
  have hDc : (P.induce Lᶜ).Connected := connected_induce_compl_of_at_most_one_neighbor
    P hcU L hLleaf ⟨xP i, hkeep i (Or.inl rfl)⟩
  let D := P.induce Lᶜ
  let f : ↥(Lᶜ) → V := fun z => z.val.val.val
  let T : Set V := Set.range f
  let F : ↥(Lᶜ) → T := fun z => ⟨f z, ⟨z, rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro b d he
      have hv := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext (Subtype.ext hv))
    · rintro ⟨v, z, rfl⟩
      exact ⟨z, rfl⟩
  let e : D ≃g G.induce T :=
    { Equiv.ofBijective F hF with map_rel_iff' := by intro b d; rfl }
  have hcT : (G.induce T).Connected := hDc.map e.toHom e.surjective
  let col : (G.induce T).Coloring (Fin 2) :=
    (G.induce T).recolorOfEquiv (Equiv.swap a 1)
      (c.comp ((Embedding.induce Lᶜ).toHom.comp e.symm.toHom))
  have hcol (z : ↥(Lᶜ)) : col (e z) = (Equiv.swap a 1) (c z.val) := by
    change (Equiv.swap a 1) (c (e.symm (e z)).val) = _
    rw [e.symm_apply_apply]
  have hbelow : ∀ z ∈ A, G.edist u z < (t : ℕ∞) := by
    intro z hz
    rcases hz with (⟨r, rfl⟩ | ⟨r, rfl⟩) | hb
    · rw [(hxy r).1]; exact_mod_cast (show t - 1 < t by omega)
    · rw [(hxy r).2.1]; exact_mod_cast (show t - 2 < t by omega)
    · exact hb.trans_lt (by exact_mod_cast (show t - 3 < t by omega))
  have hlow (z : ↥(Lᶜ)) (hz : col (e z) = 0) :
      G.edist u (f z) ≤ ((t - 2 : ℕ) : ℕ∞) := by
    have hnox : f z ∉ Set.range x := by
      intro hx
      have he : z.val = xP i ∨ z.val = xP j ∨ z.val = xP k := by
        by_contra hh
        push Not at hh
        exact z.property ⟨hx, hh⟩
      have hec : c z.val = a := by
        rcases he with hi | hj | hk
        · rw [hi]
        · rw [hj]; exact hchosen j (Or.inr (Or.inl rfl))
        · rw [hk]; exact hchosen k (Or.inr (Or.inr rfl))
      rw [hcol, hec, Equiv.swap_apply_left] at hz
      norm_num at hz
    rcases z.val.val.property with (hx | ⟨r, hr⟩) | hb
    · exact (hnox hx).elim
    · change G.edist u z.val.val.val ≤ _
      rw [← hr, (hxy r).2.1]
    · exact hb.trans (by exact_mod_cast (show t - 3 ≤ t - 2 by omega))
  have hatt : ∀ r, r = i ∨ r = j ∨ r = k →
      ∃ z : T, col z = 1 ∧ G.Adj z.val (q r) := by
    intro r hr
    let d : ↥(Lᶜ) := ⟨xP r, hkeep r hr⟩
    refine ⟨e d, ?_, ?_⟩
    · rw [hcol, hchosen r hr, Equiv.swap_apply_left]
    · exact (hxy r).2.2.1
  refine ⟨i, j, k, hij, hjk, T, ?_, hcT, col, ?_,
    hatt i (Or.inl rfl), hatt j (Or.inr (Or.inl rfl)), hatt k (Or.inr (Or.inr rfl))⟩
  · rintro z ⟨d, rfl⟩
    exact hbelow _ d.val.val.property
  · intro z hz w hw hadj
    obtain ⟨d, rfl⟩ := e.surjective z
    have hdist := G.edist_triangle (u := u) (v := f d) (w := w)
    change G.Adj (f d) w at hadj
    rw [hw, G.edist_eq_one_iff_adj.mpr hadj] at hdist
    have hh := hdist.trans (add_le_add (hlow d hz) (le_refl 1))
    have hh' : t ≤ (t - 2) + 1 := by exact_mod_cast hh
    omega

end TPerfect.Internal
end
