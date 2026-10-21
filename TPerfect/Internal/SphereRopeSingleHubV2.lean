module
public import TPerfect.TMinor
public import TPerfect.OddGirthAtLeast
public import TPerfect.QuasiFiveArithmeticRopeV2
import TPerfect.Internal.SphereRopeInducedGeometryV2
import TPerfect.Internal.BipartiteAttachmentCollapse
import TPerfect.Internal.InducedWalkTransport
import TPerfect.Internal.WalkInduceFacts
import TPerfect.Internal.TMinorTransitivity

public section
namespace TPerfect.Internal
open SimpleGraph
universe w

theorem sphere_rope_single_hub_v2 {V : Type w} [Fintype V]
    (G : SimpleGraph V) (ho : OddGirthAtLeast G 7) (u : V) (t : ℕ) (ht : 4 ≤ t)
    (hrope : ∃ (q : Fin 5 → V)
      (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))),
      is_quasi_five_arithmetic_rope_v2 G {x : V | G.edist u x = (t : ℕ∞)} q Q) :
    ∃ (W : Type w) (instW : Fintype W), letI := instW
      ∃ (H : SimpleGraph W), is_t_minor G H ∧
      ∃ (a b c hub : W) (A : H.Walk a b) (B : H.Walk b c) (D : H.Walk c a),
        Odd A.length ∧ Odd B.length ∧ Odd D.length ∧
        (A.append (B.append D)).IsCycle ∧
        (A.append (B.append D)).toSubgraph.IsInduced ∧
        hub ∉ (A.append (B.append D)).support ∧
        (∀ x, x = hub ∨ x ∈ (A.append (B.append D)).support) ∧
        H.Adj hub a ∧ H.Adj hub b ∧ H.Adj hub c := by
  classical
  obtain ⟨U,instU,H,hm,a,b,c,A,B,D,ha,hb,hd,hcy,hind,T,hdis,hwhole,hconn,col,hanti,
    has,hbs,hcs⟩ := sphere_rope_induced_geometry_v2 G ho u t ht hrope
  let : Fintype U := instU
  let C := A.append (B.append D)
  let R : Set U := {x | x ∈ C.support}
  have hdR : Disjoint R T := Set.disjoint_left.mpr (fun x hx ht => hdis x ht hx)
  obtain ⟨W,instW,K,e,hub,hmK,hhub,hwK,hsp⟩ :=
    bipartite_attachment_collapse H R T hdR hwhole col hconn hanti
  let : Fintype W := instW
  have hRA : ∀ x ∈ A.support, x ∈ R := by
    intro x hx; simp only [R,C,Set.mem_ofPred_eq,Walk.mem_support_append_iff]; exact Or.inl hx
  have hRB : ∀ x ∈ B.support, x ∈ R := by
    intro x hx; simp only [R,C,Set.mem_ofPred_eq,Walk.mem_support_append_iff]; exact Or.inr (Or.inl hx)
  have hRD : ∀ x ∈ D.support, x ∈ R := by
    intro x hx; simp only [R,C,Set.mem_ofPred_eq,Walk.mem_support_append_iff]; exact Or.inr (Or.inr hx)
  let ar : R := ⟨a,hRA a A.start_mem_support⟩
  let br : R := ⟨b,hRB b B.start_mem_support⟩
  let cr : R := ⟨c,hRD c D.start_mem_support⟩
  let AI : (H.induce R).Walk ar br := A.induce R hRA
  let BI : (H.induce R).Walk br cr := B.induce R hRB
  let DI : (H.induce R).Walk cr ar := D.induce R hRD
  let CI := AI.append (BI.append DI)
  have hCI : CI = C.induce R (fun x hx => hx) := by
    apply Walk.map_injective_of_injective (f := (Embedding.induce R).toHom) Subtype.val_injective
    simp only [CI,AI,BI,DI,C,Walk.map_append,Walk.map_induce]
    rfl
  have hcI : CI.IsCycle := by rw [hCI]; exact walk_induce_isCycle C R _ hcy
  have hiI : CI.toSubgraph.IsInduced := by rw [hCI]; exact walk_induce_isInduced C R _ hind
  have hfullI (r : R) : r ∈ CI.support := by
    have hm : CI.map (Embedding.induce R).toHom = C := by rw [hCI,Walk.map_induce]
    have hr := r.property
    change r.val ∈ C.support at hr
    have hmapSupport : CI.support.map Subtype.val = C.support := by
      calc
        CI.support.map Subtype.val =
            (CI.map (Embedding.induce R).toHom).support := by
          simpa [Embedding.coe_toHom, Embedding.induce, Embedding.comap_apply] using
            (Walk.support_map (Embedding.induce R : H.induce R ↪g H).toHom CI).symm
        _ = C.support := congrArg Walk.support hm
    rw [← hmapSupport, List.mem_map] at hr
    obtain ⟨s,hs,he⟩ := hr
    exact (Subtype.ext he) ▸ hs
  let A' := AI.map e.toHom
  let B' := BI.map e.toHom
  let D' := DI.map e.toHom
  have hmapC : A'.append (B'.append D') = CI.map e.toHom := by
    simp only [A',B',D',CI,Walk.map_append]
  refine ⟨W,instW,K,t_minor_trans hm hmK,e ar,e br,e cr,hub,A',B',D',?_,?_,?_,?_,?_,?_,?_,
    hsp ar has,hsp br hbs,hsp cr hcs⟩
  · simpa only [A',AI,Walk.length_map,walk_induce_length] using ha
  · simpa only [B',BI,Walk.length_map,walk_induce_length] using hb
  · simpa only [D',DI,Walk.length_map,walk_induce_length] using hd
  · rw [hmapC]; exact hcI.map e.injective
  · rw [hmapC]; exact walk_map_isInduced e CI hiI
  · rw [hmapC,Walk.support_map]
    intro hh
    obtain ⟨r,_,hr⟩ := List.mem_map.mp hh
    exact hhub ⟨r,hr⟩
  · intro x
    rcases hwK x with ⟨r,hr⟩ | hx
    · right; rw [hmapC,Walk.support_map]; exact List.mem_map.mpr ⟨r,hfullI r,hr⟩
    · exact Or.inl hx

end TPerfect.Internal
end
