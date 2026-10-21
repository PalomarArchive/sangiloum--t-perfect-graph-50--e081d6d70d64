module
public import TPerfect.TContraction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TPerfect.Internal.OddCycleRimCompression
import TPerfect.Internal.TContractionFacts
import TPerfect.Internal.CycleSupportRigidity
import TPerfect.Internal.TContractionPathCompression
import Mathlib.Data.List.Nodup
/-! Actual marked odd arcs after contracting a non-spoke rim vertex. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem same_rim_cycle {V : Type*} [Finite V] {G : SimpleGraph V} {a b : V}
    (C : G.Walk a a) (D : G.Walk b b) (hc : C.IsCycle)
    (hlen : D.length = C.length) (hs : ∀ x, x ∈ D.support ↔ x ∈ C.support) :
    D.IsCycle := by
  classical
  have hdn : ¬D.Nil := by
    intro hn
    have hz := Walk.length_eq_zero_iff.mpr hn
    have := hc.three_le_length
    omega
  have htailC : C.support.toFinset = C.support.tail.toFinset := by
    rw [← C.cons_tail_support, List.toFinset_cons]
    exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr (C.end_mem_tail_support hc.not_nil))
  have htailD : D.support.toFinset = D.support.tail.toFinset := by
    rw [← D.cons_tail_support, List.toFinset_cons]
    exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr (D.end_mem_tail_support hdn))
  have hsets : D.support.toFinset = C.support.toFinset := by
    ext x
    simp only [List.mem_toFinset, hs]
  have hnd : D.support.tail.Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (D.support.tail : Multiset V))).mp
    change D.support.tail.toFinset.card = D.support.tail.length
    rw [← htailD, hsets, htailC, List.toFinset_card_of_nodup hc.support_nodup]
    simp only [List.length_tail, Walk.length_support, Nat.add_sub_cancel, hlen]
  have hd : D.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨Walk.IsPath.mk' (by simpa only [D.support_tail_of_not_nil hdn] using hnd),
      hlen.symm ▸ hc.three_le_length⟩
  exact hd

private theorem compress_arc {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V) (u : V)
    (hs : G.IsIndepSet (G.neighborSet u)) {a b : V} (P : G.Walk a b)
    (hp : P.IsPath) (ho : Odd P.length) (hua : u ≠ a) (hub : u ≠ b) :
    ∃ Q : (tContraction G u hs).Walk (Quotient.mk _ a) (Quotient.mk _ b),
      Odd Q.length ∧ Q.length + (if u ∈ P.support then 2 else 0) = P.length ∧
      ∀ z, z ∈ Q.support ↔ ∃ x ∈ P.support, z = Quotient.mk (closedStarSetoid G u) x := by
  classical
  by_cases hu : u ∈ P.support
  · obtain ⟨Q, hl, hsup⟩ := tContraction_internal_path G u hs P hp hu hua hub
    refine ⟨Q, ?_, by simpa only [ite_eq_left hu] using hl, hsup⟩
    rw [Nat.odd_iff] at ho ⊢
    omega
  · obtain ⟨Q, hl, hsup⟩ := tContraction_path_avoiding_center G u hs P
      (fun x hx he => hu (he ▸ hx))
    refine ⟨Q, hl.symm ▸ ho, by simp only [ite_eq_right hu, Nat.add_zero, hl], ?_⟩
    intro z
    rw [hsup, List.mem_map]
    exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, he.symm⟩, fun ⟨x, hx, he⟩ => ⟨x, hx, he.symm⟩⟩

/-- A non-spoke rim contraction preserves three actual marked odd arcs. Each
quotient arc is constructed from its corresponding original arc; the one
containing the center loses exactly two edges. Their actual append is an
ambient induced cycle, and the outside hub and its three spokes survive. -/
theorem odd_cycle_marked_arcs_compression {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a b c hub : V)
    (A : G.Walk a b) (B : G.Walk b c) (D : G.Walk c a)
    (hcycle : (A.append (B.append D)).IsCycle)
    (hind : (A.append (B.append D)).toSubgraph.IsInduced)
    (hA : Odd A.length) (hB : Odd B.length) (hD : Odd D.length)
    (houtside : hub ∉ (A.append (B.append D)).support)
    (hwhole : ∀ x : V, x = hub ∨ x ∈ (A.append (B.append D)).support)
    (ha : G.Adj hub a) (hb : G.Adj hub b) (hc : G.Adj hub c)
    (u : V) (hu : u ∈ (A.append (B.append D)).support) (hnu : ¬ G.Adj hub u) :
    ∃ hs : G.IsIndepSet (G.neighborSet u),
      ∃ A' : (tContraction G u hs).Walk (Quotient.mk _ a) (Quotient.mk _ b),
      ∃ B' : (tContraction G u hs).Walk (Quotient.mk _ b) (Quotient.mk _ c),
      ∃ D' : (tContraction G u hs).Walk (Quotient.mk _ c) (Quotient.mk _ a),
      Odd A'.length ∧ Odd B'.length ∧ Odd D'.length ∧
      (A'.append (B'.append D')).IsCycle ∧
      (A'.append (B'.append D')).toSubgraph.IsInduced ∧
      Quotient.mk _ hub ∉ (A'.append (B'.append D')).support ∧
      (∀ z : Quotient (closedStarSetoid G u), z = Quotient.mk _ hub ∨ z ∈ (A'.append (B'.append D')).support) ∧
      (letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
       Fintype.card (Quotient (closedStarSetoid G u)) < Fintype.card V) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ a) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ b) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ c) := by
  classical
  obtain ⟨hs, v, W, hW, hiW, _, hlW, hoW, hwW, hcard, ha', hb', hc'⟩ :=
    odd_cycle_rim_compression G a b c hub A B D hcycle hind hA hB hD
      houtside hwhole ha hb hc u hu hnu
  have hua : u ≠ a := fun he => hnu (he ▸ ha)
  have hub' : u ≠ b := fun he => hnu (he ▸ hb)
  have huc : u ≠ c := fun he => hnu (he ▸ hc)
  have hAn : ¬A.Nil := fun hn => by have := Walk.length_eq_zero_iff.mpr hn; have := hA.pos; omega
  have hBDn : ¬(B.append D).Nil := by
    intro hn
    have hz := Walk.length_eq_zero_iff.mpr hn
    rw [Walk.length_append] at hz
    have := hB.pos
    omega
  have hpA := hcycle.isPath_of_append_left hBDn
  have hpBD := hcycle.isPath_of_append_right hAn
  obtain ⟨A', hoA', hlA', hsA'⟩ := compress_arc G u hs A hpA hA hua hub'
  obtain ⟨B', hoB', hlB', hsB'⟩ := compress_arc G u hs B hpBD.of_append_left hB hub' huc
  obtain ⟨D', hoD', hlD', hsD'⟩ := compress_arc G u hs D hpBD.of_append_right hD huc hua
  let Q := A'.append (B'.append D')
  have htail := hcycle.support_nodup
  rw [Walk.tail_support_append, Walk.tail_support_append] at htail
  have htA : u ∈ A.support → u ∈ A.support.tail := fun h =>
    (A.mem_support_iff.mp h).resolve_left hua
  have htB : u ∈ B.support → u ∈ B.support.tail := fun h =>
    (B.mem_support_iff.mp h).resolve_left hub'
  have htD : u ∈ D.support → u ∈ D.support.tail := fun h =>
    (D.mem_support_iff.mp h).resolve_left huc
  have hnAB : ¬(u ∈ A.support ∧ u ∈ B.support) := fun ⟨h1,h2⟩ =>
    (List.disjoint_of_nodup_append htail) (htA h1) (List.mem_append_left _ (htB h2))
  have hnAD : ¬(u ∈ A.support ∧ u ∈ D.support) := fun ⟨h1,h2⟩ =>
    (List.disjoint_of_nodup_append htail) (htA h1) (List.mem_append_right _ (htD h2))
  have hnBD : ¬(u ∈ B.support ∧ u ∈ D.support) := fun ⟨h1,h2⟩ =>
    (List.disjoint_of_nodup_append (List.Nodup.of_append_right htail)) (htB h1) (htD h2)
  have hlQ : Q.length + 2 = (A.append (B.append D)).length := by
    have hum := hu
    simp only [Walk.mem_support_append_iff] at hum
    have hcost : (if u ∈ A.support then 2 else 0) +
        (if u ∈ B.support then 2 else 0) + (if u ∈ D.support then 2 else 0) = 2 := by
      by_cases h1 : u ∈ A.support
      · have h2 : u ∉ B.support := fun h => hnAB ⟨h1, h⟩
        have h3 : u ∉ D.support := fun h => hnAD ⟨h1, h⟩
        simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
      · by_cases h2 : u ∈ B.support
        · have h3 : u ∉ D.support := fun h => hnBD ⟨h2, h⟩
          simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
        · have h3 : u ∈ D.support := (hum.resolve_left h1).resolve_left h2
          simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    simp only [Q, Walk.length_append]
    omega
  have hsupQ : ∀ z, z ∈ Q.support ↔
      ∃ x ∈ (A.append (B.append D)).support, z = Quotient.mk (closedStarSetoid G u) x := by
    intro z
    simp only [Q, Walk.mem_support_append_iff, hsA', hsB', hsD']
    constructor
    · rintro (⟨x, hx, he⟩ | ⟨x, hx, he⟩ | ⟨x, hx, he⟩)
      · exact ⟨x, Or.inl hx, he⟩
      · exact ⟨x, Or.inr (Or.inl hx), he⟩
      · exact ⟨x, Or.inr (Or.inr hx), he⟩
    · rintro ⟨x, hx, he⟩
      rcases hx with hx | hx | hx
      · exact Or.inl ⟨x, hx, he⟩
      · exact Or.inr (Or.inl ⟨x, hx, he⟩)
      · exact Or.inr (Or.inr ⟨x, hx, he⟩)
  have hhubu : hub ≠ u := fun he => houtside (he ▸ hu)
  have hnh : ¬G.Adj u hub := fun h => hnu h.symm
  have hoQ : Quotient.mk (closedStarSetoid G u) hub ∉ Q.support := by
    intro h
    obtain ⟨x, hx, he⟩ := (hsupQ _).mp h
    exact houtside ((closed_star_mk_eq_outside_iff G u hub hhubu hnh x).mp he.symm ▸ hx)
  have hwQ : ∀ z : Quotient (closedStarSetoid G u), z = Quotient.mk _ hub ∨ z ∈ Q.support := by
    intro z
    induction z using Quotient.inductionOn with
    | h x =>
      rcases hwhole x with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ((hsupQ _).mpr ⟨x,hx,rfl⟩)
  have hsame : ∀ z, z ∈ Q.support ↔ z ∈ W.support := by
    intro z
    constructor
    · intro hz
      exact (hwW z).resolve_left (fun he => hoQ (he ▸ hz))
    · intro hz
      exact (hwQ z).resolve_left (fun he => hoW (he ▸ hz))
  have hQ := same_rim_cycle W Q hW (by omega) hsame
  have hiQ := cycle_isInduced_of_support (tContraction G u hs) W Q hW hiW hQ
    (fun z => (hsame z).symm)
  exact ⟨hs, A', B', D', hoA', hoB', hoD', hQ, hiQ, hoQ, hwQ, hcard, ha', hb', hc'⟩

end TPerfect.Internal
end
