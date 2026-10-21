module
public import TPerfect.TContraction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TPerfect.Internal.TContractionFacts
import TPerfect.Internal.WalkInduceFacts
import Mathlib.Data.List.Nodup
public section
namespace TPerfect.Internal
open SimpleGraph

/-- A path avoiding the center maps to the quotient without deleting edges. -/
theorem tContraction_path_avoiding_center {V : Type*} [Finite V] (G : SimpleGraph V) (u : V)
    (hs : G.IsIndepSet (G.neighborSet u)) {a b : V} (P : G.Walk a b)
    (havoid : ∀ x ∈ P.support, x ≠ u) :
    ∃ Q : (tContraction G u hs).Walk (Quotient.mk _ a) (Quotient.mk _ b),
      Q.length = P.length ∧ Q.support = P.support.map (Quotient.mk _) := by
  let I := P.induce {x | x ≠ u} havoid
  let f := tContractionDeleteHom G u hs
  refine ⟨I.map f, ?_, ?_⟩
  · calc
      (I.map f).length = I.length := Walk.length_map f I
      _ = P.length := walk_induce_length P _ havoid
  · have hP : I.support.map Subtype.val = P.support := by
      calc
        I.support.map Subtype.val =
            (I.map (Embedding.induce {x | x ≠ u}).toHom).support := by
          simpa [Embedding.induce, Embedding.coe_toHom] using
            (Walk.support_map (Embedding.induce {x | x ≠ u}).toHom I).symm
        _ = P.support := congrArg Walk.support (Walk.map_induce P havoid)
    calc
      (I.map f).support = I.support.map f := Walk.support_map f I
      _ = I.support.map ((Quotient.mk (closedStarSetoid G u)) ∘ Subtype.val) := by
        simp [f, List.map_congr_left]
      _ = P.support.map (Quotient.mk (closedStarSetoid G u)) := by
        rw [← List.map_map, hP]

/-- Remove the two edges incident with an internal path vertex, then map the
remaining pieces to the actual quotient, joining their identified endpoints. -/
theorem tContraction_internal_path {V : Type*} [Finite V] (G : SimpleGraph V) (u : V)
    (hs : G.IsIndepSet (G.neighborSet u)) {a b : V} (P : G.Walk a b)
    (hp : P.IsPath) (hu : u ∈ P.support) (hua : u ≠ a) (hub : u ≠ b) :
    ∃ Q : (tContraction G u hs).Walk (Quotient.mk _ a) (Quotient.mk _ b),
      Q.length + 2 = P.length ∧
      ∀ z, z ∈ Q.support ↔ ∃ x ∈ P.support, z = Quotient.mk (closedStarSetoid G u) x := by
  classical
  obtain ⟨L, R, hL, hR, he⟩ := hp.mem_support_iff_exists_append.mp hu
  have hLn : ¬ L.Nil := Walk.not_nil_of_ne hua.symm
  have hRn : ¬ R.Nil := Walk.not_nil_of_ne hub
  have hLu := L.adj_penultimate hLn
  have hRu := R.adj_snd hRn
  let L' := L.dropLast
  let R' := R.tail
  have heL : L'.concat hLu = L := Walk.concat_dropLast hLu
  have hspL : L.support = L'.support.concat u :=
    (congrArg Walk.support heL).symm.trans (by
      simpa only [List.concat_eq_append] using Walk.support_concat L' hLu)
  have havL : ∀ x ∈ L'.support, x ≠ u := by
    have hn := (List.nodup_concat _ _).mp (hspL ▸ hL.support_nodup)
    exact fun x hx heq => hn.1 (heq ▸ hx)
  have havR : ∀ x ∈ R'.support, x ≠ u := by
    have hn := hR.support_nodup
    rw [← R.cons_tail_support] at hn
    intro x hx heq
    have hx' : x ∈ R.tail.support := hx
    rw [R.support_tail_of_not_nil hRn] at hx'
    exact (List.nodup_cons.mp hn).1 (heq ▸ hx')
  obtain ⟨QL, hlQL, hsQL⟩ := tContraction_path_avoiding_center G u hs L' havL
  obtain ⟨QR, hlQR, hsQR⟩ := tContraction_path_avoiding_center G u hs R' havR
  have heq : Quotient.mk (closedStarSetoid G u) L.penultimate = Quotient.mk _ R.snd := by
    exact ((closed_star_mk_eq_hub_iff G u L.penultimate).mpr (Or.inr hLu.symm)).trans
      ((closed_star_mk_eq_hub_iff G u R.snd).mpr (Or.inr hRu)).symm
  let Q := (QL.copy rfl heq).append QR
  refine ⟨Q, ?_, ?_⟩
  · have hlL := congrArg Walk.length heL
    have hlR := Walk.length_tail_add_one hRn
    simp only [Walk.length_concat] at hlL
    have hlP : P.length = L.length + R.length := by rw [he, Walk.length_append]
    simp only [Q, Walk.length_append, Walk.length_copy]
    change R'.length + 1 = R.length at hlR
    omega
  · intro z
    constructor
    · intro hz
      simp only [Q, Walk.mem_support_append_iff, Walk.support_copy, hsQL, hsQR, List.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · refine ⟨x, ?_, rfl⟩
        rw [he, Walk.mem_support_append_iff]
        exact Or.inl (by rw [hspL]; simp only [List.concat_eq_append, List.mem_append]; exact Or.inl hx)
      · refine ⟨x, ?_, rfl⟩
        rw [he, Walk.mem_support_append_iff]
        have hx' : x ∈ R.tail.support := hx
        rw [R.support_tail_of_not_nil hRn] at hx'
        exact Or.inr (List.mem_of_mem_tail hx')
    · rintro ⟨x, hx, rfl⟩
      have hcenter : Quotient.mk (closedStarSetoid G u) u ∈ Q.support := by
        apply (Walk.mem_support_append_iff _ _).mpr
        apply Or.inl
        rw [Walk.support_copy, hsQL, List.mem_map]
        exact ⟨L.penultimate, L'.end_mem_support,
          (closed_star_mk_eq_hub_iff G u L.penultimate).mpr (Or.inr hLu.symm)⟩
      rw [he, Walk.mem_support_append_iff] at hx
      rcases hx with hx | hx
      · rw [hspL, List.concat_eq_append, List.mem_append] at hx
        rcases hx with hx | hx
        · apply (Walk.mem_support_append_iff _ _).mpr
          apply Or.inl
          rw [Walk.support_copy, hsQL]
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        · have heq : x = u := List.mem_singleton.mp hx
          exact heq ▸ hcenter
      · rw [← R.cons_tail_support, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hcenter
        · apply (Walk.mem_support_append_iff _ _).mpr
          apply Or.inr
          rw [hsQR]
          refine List.mem_map.mpr ⟨x, ?_, rfl⟩
          change x ∈ R.tail.support
          rwa [R.support_tail_of_not_nil hRn]

end TPerfect.Internal
end
