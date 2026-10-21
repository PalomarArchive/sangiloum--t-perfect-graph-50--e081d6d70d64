module
public import TPerfect.TContraction
import TPerfect.Internal.TContractionFacts
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fintype.EquivFin

/-! Validity, strict decrease and spoke preservation for a non-spoke rim contraction. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem cycle_neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (u hub : V)
    (C : G.Walk u u) (hc : C.IsCycle) (hi : C.toSubgraph.IsInduced)
    (hwhole : ∀ x : V, x = hub ∨ x ∈ C.support) (hnh : ¬ G.Adj u hub) :
    G.neighborSet u = {C.snd, C.penultimate} := by
  ext x
  change G.Adj u x ↔ _
  rw [← hc.neighborSet_toSubgraph_endpoint]
  constructor
  · intro hux
    rcases hwhole x with rfl | hx
    · exact (hnh hux).elim
    · exact hi C.start_mem_verts_toSubgraph (C.mem_verts_toSubgraph.mpr hx) hux
  · intro hux
    exact hux.adj_sub

private theorem cycle_neighbors_not_adj {V : Type*} {G : SimpleGraph V} {u : V}
    (C : G.Walk u u) (hc : C.IsCycle) (hi : C.toSubgraph.IsInduced)
    (hlen : 5 ≤ C.length) : ¬ G.Adj C.snd C.penultimate := by
  intro hadj
  have hs : C.snd ∈ C.toSubgraph.verts := C.mem_verts_toSubgraph.mpr (C.getVert_mem_support 1)
  have hp : C.penultimate ∈ C.toSubgraph.verts :=
    C.mem_verts_toSubgraph.mpr (C.getVert_mem_support _)
  have hmem : C.penultimate ∈ C.toSubgraph.neighborSet C.snd := hi hs hp hadj
  rw [hc.neighborSet_toSubgraph_internal (i := 1) (by decide) (by omega)] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h
  · have he := hc.getVert_injOn' (show C.length - 1 ≤ C.length - 1 from le_rfl)
      (show 1 - 1 ≤ C.length - 1 by omega) h
    omega
  · have he := hc.getVert_injOn' (show C.length - 1 ≤ C.length - 1 from le_rfl)
      (show 1 + 1 ≤ C.length - 1 by omega) h
    omega

private theorem mem_support_of_length_one {V : Type*} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) (hp : p.length = 1) (hx : x ∈ p.support) : x = a ∨ x = b := by
  obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  have he : n = 0 ∨ n = p.length := by omega
  rcases he with rfl | rfl
  · exact Or.inl (by simpa only [Walk.getVert_zero] using hn.symm)
  · exact Or.inr (by simpa only [Walk.getVert_length] using hn.symm)

/-- A non-spoke rim vertex has a stable neighborhood; its actual t-contraction
strictly decreases the carrier and preserves the hub and all three spokes.
This is the setup for the separate quotient-rim compression construction. -/
theorem odd_cycle_hub_contraction_setup {V : Type*} [Fintype V]
    (G : SimpleGraph V) (a b c hub : V)
    (A : G.Walk a b) (B : G.Walk b c) (D : G.Walk c a)
    (hcycle : (A.append (B.append D)).IsCycle)
    (hind : (A.append (B.append D)).toSubgraph.IsInduced)
    (hA : Odd A.length) (hB : Odd B.length) (hD : Odd D.length)
    (houtside : hub ∉ (A.append (B.append D)).support)
    (hwhole : ∀ x : V, x = hub ∨ x ∈ (A.append (B.append D)).support)
    (ha : G.Adj hub a) (hb : G.Adj hub b) (hc : G.Adj hub c)
    (u : V) (hu : u ∈ (A.append (B.append D)).support) (hnu : ¬ G.Adj hub u) :
    5 ≤ (A.append (B.append D)).length ∧
    ∃ hs : G.IsIndepSet (G.neighborSet u),
      (letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
       Fintype.card (Quotient (closedStarSetoid G u)) < Fintype.card V) ∧
      (∀ x ∈ (A.append (B.append D)).support,
        Quotient.mk (closedStarSetoid G u) x ≠ Quotient.mk (closedStarSetoid G u) hub) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ a) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ b) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ c) := by
  classical
  let C := A.append (B.append D)
  have hua : u ≠ a := fun he => hnu (he ▸ ha)
  have hub' : u ≠ b := fun he => hnu (he ▸ hb)
  have huc : u ≠ c := fun he => hnu (he ▸ hc)
  have hlen : 5 ≤ C.length := by
    have hAp := hA.pos
    have hBp := hB.pos
    have hDp := hD.pos
    have hodd : Odd C.length := by
      simpa only [C, Walk.length_append] using hA.add_even (hB.add_odd hD)
    have hmod := Nat.odd_iff.mp hodd
    have hthree := hcycle.three_le_length
    by_contra hn
    have hsum : C.length = A.length + (B.length + D.length) := Walk.length_append _ _ |>.trans
      (congrArg (A.length + ·) (Walk.length_append B D))
    have hAl : A.length = 1 := by omega
    have hBl : B.length = 1 := by omega
    have hDl : D.length = 1 := by omega
    have hum := hu
    simp only [Walk.mem_support_append_iff] at hum
    rcases hum with hu | hu | hu
    · exact (mem_support_of_length_one A hAl hu).elim hua hub'
    · exact (mem_support_of_length_one B hBl hu).elim hub' huc
    · exact (mem_support_of_length_one D hDl hu).elim huc hua
  let R := C.rotate u hu
  have hR : R.IsCycle := hcycle.rotate hu
  have hiR : R.toSubgraph.IsInduced := by
    simpa only [R, Walk.toSubgraph_rotate] using hind
  have hwholeR : ∀ x : V, x = hub ∨ x ∈ R.support := by
    intro x
    exact (hwhole x).imp_right (fun hx => (C.mem_support_rotate_iff u hu).mpr hx)
  have hnh : ¬ G.Adj u hub := fun h => hnu h.symm
  have hlR : 5 ≤ R.length := by
    have he : R.length = C.length := by
      dsimp [R]
      rw [Walk.rotate, Walk.length_append, Nat.add_comm, ← Walk.length_append, Walk.take_spec]
    exact he.symm ▸ hlen
  have hn := cycle_neighbors G u hub R hR hiR hwholeR hnh
  have hna := cycle_neighbors_not_adj R hR hiR hlR
  have hs : G.IsIndepSet (G.neighborSet u) := by
    rw [hn]
    intro x hx y hy hne hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hne rfl
    · exact hna hxy
    · exact hna hxy.symm
    · exact hne rfl
  have huh : hub ≠ u := fun he => houtside (he ▸ hu)
  have hclass : ∀ x ∈ C.support,
      Quotient.mk (closedStarSetoid G u) x ≠ Quotient.mk (closedStarSetoid G u) hub := by
    intro x hx he
    exact houtside ((closed_star_mk_eq_outside_iff G u hub huh hnh x).mp he ▸ hx)
  have hspoke : ∀ z, G.Adj hub z →
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ z) := by
    intro z hz
    refine ⟨?_, hub, z, rfl, rfl, hz⟩
    intro he
    exact hz.ne ((closed_star_mk_eq_outside_iff G u hub huh hnh z).mp he.symm).symm
  refine ⟨hlen, hs, ?_, hclass, hspoke a ha, hspoke b hb, hspoke c hc⟩
  letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
  apply Fintype.card_lt_of_surjective_not_injective (Quotient.mk (closedStarSetoid G u))
    Quotient.mk_surjective
  intro hinj
  have hadj : G.Adj u R.snd := R.adj_snd hR.not_nil
  have he := (closed_star_mk_eq_hub_iff G u R.snd).mpr (Or.inr hadj)
  exact hadj.ne (hinj he).symm

end TPerfect.Internal
end
