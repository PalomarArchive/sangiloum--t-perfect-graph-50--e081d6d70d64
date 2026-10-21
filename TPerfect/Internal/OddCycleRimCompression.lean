module
public import TPerfect.TContraction
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TPerfect.Internal.TContractionFacts
import TPerfect.Internal.WalkInduceFacts
import TPerfect.Internal.OddCycleHubContraction
import Mathlib.Data.List.Nodup

/-! Compression of the actual rim after a non-spoke t-contraction. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem copy_toSubgraph {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (P : G.Walk a b) (ha : a = a') (hb : b = b') :
    (P.copy ha hb).toSubgraph = P.toSubgraph := by
  subst_vars
  rfl

private theorem compress_path {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u hub v w : V) (P : G.Walk v w)
    (hs : G.IsIndepSet (G.neighborSet u)) (hp : P.IsPath)
    (hi : P.toSubgraph.IsInduced) (hlen : 3 ≤ P.length)
    (havoid : ∀ x ∈ P.support, x ≠ u)
    (hn : ∀ x, G.Adj u x ↔ x = v ∨ x = w)
    (huv : G.Adj u v) (huw : G.Adj u w)
    (hh : hub ≠ u) (hnh : ¬ G.Adj u hub) (hout : hub ∉ P.support)
    (hwhole : ∀ x : V, x = hub ∨ x = u ∨ x ∈ P.support) :
    ∃ W : (tContraction G u hs).Walk (Quotient.mk _ v) (Quotient.mk _ v),
      W.IsCycle ∧ W.toSubgraph.IsInduced ∧ W.length = P.length ∧
      Quotient.mk _ hub ∉ W.support ∧
      ∀ z : Quotient (closedStarSetoid G u), z = Quotient.mk _ hub ∨ z ∈ W.support := by
  classical
  let mk := Quotient.mk (closedStarSetoid G u)
  let I := P.induce {x | x ≠ u} havoid
  let f := tContractionDeleteHom G u hs
  have hev : mk v = mk u := (closed_star_mk_eq_hub_iff G u v).mpr (Or.inr huv)
  have hew : mk w = mk u := (closed_star_mk_eq_hub_iff G u w).mpr (Or.inr huw)
  let W := (I.map f).copy rfl (hew.trans hev.symm)
  have hlenW : W.length = P.length := by
    calc
      W.length = (I.map f).length := Walk.length_copy _ _ _
      _ = I.length := Walk.length_map f I
      _ = P.length := walk_induce_length P _ havoid
  have hP : I.support.map Subtype.val = P.support := by
    calc
      I.support.map Subtype.val =
          (I.map (Embedding.induce {x | x ≠ u}).toHom).support := by
        simpa [Embedding.coe_toHom, Embedding.induce, Embedding.comap_apply] using
          (Walk.support_map (Embedding.induce {x | x ≠ u} : (G.induce {x | x ≠ u}) ↪g G).toHom I).symm
      _ = P.support := congrArg Walk.support (Walk.map_induce P havoid)
  have hsup : W.support = P.support.map mk := by
    calc
      W.support = (I.map f).support := Walk.support_copy _ _ _
      _ = I.support.map f := Walk.support_map f I
      _ = I.support.map (mk ∘ Subtype.val) := by simp [f, mk, List.map_congr_left]
      _ = P.support.map mk := by rw [← List.map_map, hP]
  have hnoth : mk hub ∉ W.support := by
    rw [hsup, List.mem_map]
    rintro ⟨x, hx, he⟩
    exact hout ((closed_star_mk_eq_outside_iff G u hub hh hnh x).mp he ▸ hx)
  have hvnot : v ∉ P.support.tail := by
    have h := hp.support_nodup
    rw [← P.cons_tail_support] at h
    exact (List.nodup_cons.mp h).1
  have hnd : W.support.tail.Nodup := by
    rw [hsup, ← List.map_tail]
    apply List.Nodup.map_on (d := hp.support_nodup.tail)
    intro x hx y hy he
    rcases (Quotient.exact he : x = y ∨
      ((x = u ∨ G.Adj u x) ∧ (y = u ∨ G.Adj u y))) with he | he
    · exact he
    · have hxw := (hn x).mp (he.1.resolve_left (havoid x (List.mem_of_mem_tail hx)))
      have hyw := (hn y).mp (he.2.resolve_left (havoid y (List.mem_of_mem_tail hy)))
      have hxv : x ≠ v := fun h => hvnot (h ▸ hx)
      have hyv : y ≠ v := fun h => hvnot (h ▸ hy)
      exact (hxw.resolve_left hxv).trans (hyw.resolve_left hyv).symm
  have hWn : ¬ W.Nil := by
    intro h
    have hz := Walk.nil_iff_length_eq.mp h
    omega
  have htailNodup : W.tail.support.Nodup :=
    (W.support_tail_of_not_nil hWn).symm ▸ hnd
  have hWlength : 3 ≤ W.length := by rw [hlenW]; exact hlen
  have hcyc : W.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨Walk.IsPath.mk' htailNodup, hWlength⟩
  have hedge : ∀ x y, P.toSubgraph.Adj x y → W.toSubgraph.Adj (mk x) (mk y) := by
    intro x y hxy
    have he : I.map (Embedding.induce (G := G) {x | x ≠ u}).toHom = P := Walk.map_induce P havoid
    have hto : I.toSubgraph.map (Embedding.induce {x | x ≠ u}).toHom = P.toSubgraph := by
      calc
        I.toSubgraph.map (Embedding.induce {x | x ≠ u}).toHom =
            (I.map (Embedding.induce {x | x ≠ u}).toHom).toSubgraph :=
          (Walk.toSubgraph_map _ I).symm
        _ = P.toSubgraph := congrArg Walk.toSubgraph he
    rw [← hto, Subgraph.map_adj] at hxy
    obtain ⟨x', y', hxy', hx, hy⟩ := hxy
    have hWto : W.toSubgraph = I.toSubgraph.map f := by
      calc
        W.toSubgraph = (I.map f).toSubgraph := copy_toSubgraph _ _ _
        _ = I.toSubgraph.map f := Walk.toSubgraph_map f I
    rw [hWto, Subgraph.map_adj]
    exact ⟨x', y', hxy', congrArg mk hx, congrArg mk hy⟩
  have hiW : W.toSubgraph.IsInduced := by
    intro x hx y hy hxy
    obtain ⟨hne, a, b, ha, hb, hab⟩ := hxy
    have hax : a ∈ P.support := by
      rcases hwhole a with haH | haU | haP
      · apply False.elim
        apply hnoth
        have hm := W.mem_verts_toSubgraph.mp hx
        change mk a = x at ha
        rw [← ha, haH] at hm
        exact hm
      · have hbU : mk b = mk u := (closed_star_mk_eq_hub_iff G u b).mpr (Or.inr (haU ▸ hab))
        exact (hne (ha.symm.trans ((congrArg mk haU).trans (hbU.symm.trans hb)))).elim
      · exact haP
    have hby : b ∈ P.support := by
      rcases hwhole b with hbH | hbU | hbP
      · apply False.elim
        apply hnoth
        have hm := W.mem_verts_toSubgraph.mp hy
        change mk b = y at hb
        rw [← hb, hbH] at hm
        exact hm
      · have haU : mk a = mk u := (closed_star_mk_eq_hub_iff G u a).mpr (Or.inr (hbU ▸ hab.symm))
        exact (hne (ha.symm.trans (haU.trans ((congrArg mk hbU).symm.trans hb)))).elim
      · exact hbP
    have he := hedge a b (hi (P.mem_verts_toSubgraph.mpr hax) (P.mem_verts_toSubgraph.mpr hby) hab)
    exact ha ▸ hb ▸ he
  refine ⟨W, hcyc, hiW, hlenW, hnoth, ?_⟩
  intro z
  induction z using Quotient.inductionOn with
  | h x =>
    rcases hwhole x with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (show mk _ ∈ W.support from hev ▸ W.start_mem_support)
    · exact Or.inr (hsup.symm ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem compress_cycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u hub : V) (C : G.Walk u u) (hs : G.IsIndepSet (G.neighborSet u))
    (hc : C.IsCycle) (hi : C.toSubgraph.IsInduced) (hlen : 5 ≤ C.length)
    (hout : hub ∉ C.support) (hnh : ¬ G.Adj u hub)
    (hwhole : ∀ x : V, x = hub ∨ x ∈ C.support) :
    ∃ v : Quotient (closedStarSetoid G u), ∃ W : (tContraction G u hs).Walk v v,
      W.IsCycle ∧ W.toSubgraph.IsInduced ∧ W.length + 2 = C.length ∧
      Quotient.mk _ hub ∉ W.support ∧
      ∀ z : Quotient (closedStarSetoid G u), z = Quotient.mk _ hub ∨ z ∈ W.support := by
  classical
  cases C with
  | nil => simp at hlen
  | @cons _ v _ huv p =>
    have hp : p.IsPath := ((Walk.cons_isCycle_iff p huv).mp hc).1
    have hpn : ¬ p.Nil := Walk.not_nil_of_isCycle_cons hc
    let P := p.dropLast
    have hwu := p.adj_penultimate hpn
    have he : P.concat hwu = p := Walk.concat_dropLast hwu
    have hsp : p.support = P.support.concat u := by
      exact (congrArg Walk.support he).symm.trans (by
        simpa only [List.concat_eq_append] using Walk.support_concat P hwu)
    have hnod : u ∉ P.support ∧ P.support.Nodup := by
      exact (List.nodup_concat _ _).mp (hsp ▸ hp.support_nodup)
    have hav : ∀ x ∈ P.support, x ≠ u := by
      intro x hx heq
      exact hnod.1 (heq ▸ hx)
    have hsub : ∀ x ∈ P.support, x ∈ (Walk.cons huv p).support := by
      intro x hx
      simp only [Walk.support_cons, List.mem_cons, hsp, List.concat_eq_append, List.mem_append]
      exact Or.inr (Or.inl hx)
    have hPind : P.toSubgraph.IsInduced := by
      intro x hx y hy hxy
      have hxx := P.mem_verts_toSubgraph.mp hx
      have hyy := P.mem_verts_toSubgraph.mp hy
      have hC := hi ((Walk.cons huv p).mem_verts_toSubgraph.mpr (hsub x hxx))
        ((Walk.cons huv p).mem_verts_toSubgraph.mpr (hsub y hyy)) hxy
      rw [← he, Walk.concat_eq_append, Walk.toSubgraph, Walk.toSubgraph_append,
        Walk.toSubgraph_cons_nil_eq_subgraphOfAdj] at hC
      simp only [Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk] at hC
      rcases hC with h | h | h
      · rcases h with h | h
        · exact ((hav x hxx) h.1.symm).elim
        · exact ((hav y hyy) h.1.symm).elim
      · exact h
      · rcases h with h | h
        · exact ((hav y hyy) h.2.symm).elim
        · exact ((hav x hxx) h.2.symm).elim
    have hn : ∀ x, G.Adj u x ↔ x = v ∨ x = p.penultimate := by
      intro x
      have hne := hc.neighborSet_toSubgraph_endpoint
      have heq : (Walk.cons huv p).penultimate = p.penultimate :=
        Walk.penultimate_cons_of_not_nil huv p hpn
      constructor
      · intro hux
        have hx : x ∈ (Walk.cons huv p).support := (hwhole x).resolve_left
          (fun heq => hnh (heq ▸ hux))
        have hm := hi (Walk.cons huv p).start_mem_verts_toSubgraph
          ((Walk.cons huv p).mem_verts_toSubgraph.mpr hx) hux
        change x ∈ (Walk.cons huv p).toSubgraph.neighborSet u at hm
        rw [hne] at hm
        simpa only [Walk.snd_cons, heq, Set.mem_insert_iff, Set.mem_singleton_iff] using hm
      · rintro (rfl | rfl)
        · exact huv
        · exact hwu.symm
    have hlenP : P.length + 2 = (Walk.cons huv p).length := by
      have hl := congrArg Walk.length he
      simp only [Walk.length_concat, Walk.length_cons] at hl ⊢
      omega
    have hh : hub ≠ u := fun heq => hout (heq ▸ (Walk.cons huv p).start_mem_support)
    have hwP : ∀ x : V, x = hub ∨ x = u ∨ x ∈ P.support := by
      intro x
      rcases hwhole x with h | h
      · exact Or.inl h
      · simp only [Walk.support_cons, List.mem_cons, hsp, List.concat_eq_append, List.mem_append] at h
        tauto
    obtain ⟨W, hW, hiW, hlW, hoW, hwW⟩ := compress_path G u hub v p.penultimate P hs
      (Walk.IsPath.mk' hnod.2) hPind (by omega) hav hn huv hwu.symm hh hnh
      (fun h => hout (hsub hub h)) hwP
    exact ⟨_, W, hW, hiW, by omega, hoW, hwW⟩

/-- Contracting a non-spoke vertex of an induced rim with three odd arcs produces
an actual induced odd quotient rim, of length exactly two less. The quotient
carrier still consists of this rim and its outside hub, and the three original
spokes survive. Relocation of the three marked odd arcs is a separate step. -/
theorem odd_cycle_rim_compression {V : Type*} [Fintype V]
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
      ∃ v : Quotient (closedStarSetoid G u), ∃ W : (tContraction G u hs).Walk v v,
      W.IsCycle ∧ W.toSubgraph.IsInduced ∧ Odd W.length ∧
      W.length + 2 = (A.append (B.append D)).length ∧
      Quotient.mk _ hub ∉ W.support ∧
      (∀ z : Quotient (closedStarSetoid G u), z = Quotient.mk _ hub ∨ z ∈ W.support) ∧
      (letI := Fintype.ofFinite (Quotient (closedStarSetoid G u))
       Fintype.card (Quotient (closedStarSetoid G u)) < Fintype.card V) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ a) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ b) ∧
      (tContraction G u hs).Adj (Quotient.mk _ hub) (Quotient.mk _ c) := by
  classical
  obtain ⟨hlen, hs, hcard, _, ha', hb', hc'⟩ := odd_cycle_hub_contraction_setup
    G a b c hub A B D hcycle hind hA hB hD houtside hwhole ha hb hc u hu hnu
  let C := A.append (B.append D)
  let R := C.rotate u hu
  change 5 ≤ C.length at hlen
  have hlenR : R.length = C.length := by
    dsimp [R]
    exact Walk.length_rotate C u hu
  have hiR : R.toSubgraph.IsInduced := by
    simpa only [R, Walk.toSubgraph_rotate] using hind
  have hoR : hub ∉ R.support := fun h => houtside ((C.mem_support_rotate_iff u hu).mp h)
  have hwR : ∀ x : V, x = hub ∨ x ∈ R.support := fun x =>
    (hwhole x).imp_right (fun h => (C.mem_support_rotate_iff u hu).mpr h)
  obtain ⟨v, W, hW, hiW, hlW, hoW, hwW⟩ := compress_cycle G u hub R hs
    (hcycle.rotate hu) hiR (by omega) hoR (fun h => hnu h.symm) hwR
  have hoddC : Odd C.length := by
    simpa only [C, Walk.length_append] using hA.add_even (hB.add_odd hD)
  have hoddW : Odd W.length := by
    rw [Nat.odd_iff] at hoddC ⊢
    omega
  exact ⟨hs, v, W, hW, hiW, hoddW, hlW.trans hlenR, hoW, hwW, hcard, ha', hb', hc'⟩

end TPerfect.Internal
end
