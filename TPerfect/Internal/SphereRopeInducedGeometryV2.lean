module
public import TPerfect.TMinor
public import TPerfect.OddGirthAtLeast
public import TPerfect.QuasiFiveArithmeticRopeV2
import TPerfect.Internal.SphereRopeGeometryV2
import TPerfect.Internal.InducedWalkTransport
import TPerfect.Internal.WalkInduceFacts

public section
namespace TPerfect.Internal
open SimpleGraph
universe w

theorem sphere_rope_induced_geometry_v2 {V : Type w} [Fintype V]
    (G : SimpleGraph V) (ho : OddGirthAtLeast G 7) (u : V) (t : ℕ) (ht : 4 ≤ t)
    (hrope : ∃ (q : Fin 5 → V)
      (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))),
      is_quasi_five_arithmetic_rope_v2 G {x : V | G.edist u x = (t : ℕ∞)} q Q) :
    ∃ (W : Type w) (instW : Fintype W), letI := instW
      ∃ (H : SimpleGraph W), is_t_minor G H ∧
      ∃ (a b c : W) (A : H.Walk a b) (B : H.Walk b c) (D : H.Walk c a),
        Odd A.length ∧ Odd B.length ∧ Odd D.length ∧
        (A.append (B.append D)).IsCycle ∧
        (A.append (B.append D)).toSubgraph.IsInduced ∧
        ∃ T : Set W, (∀ x ∈ T, x ∉ (A.append (B.append D)).support) ∧
          (∀ x : W, x ∈ (A.append (B.append D)).support ∨ x ∈ T) ∧
          (H.induce T).Connected ∧ ∃ col : (H.induce T).Coloring (Fin 2),
            (∀ z : T, col z = 0 → ∀ r ∈ (A.append (B.append D)).support,
              ¬ H.Adj z.val r) ∧
            (∃ z : T, col z = 1 ∧ H.Adj z.val a) ∧
            (∃ z : T, col z = 1 ∧ H.Adj z.val b) ∧
            (∃ z : T, col z = 1 ∧ H.Adj z.val c) := by
  classical
  obtain ⟨a,b,c,A,B,D,ha,hb,hd,hcy,hind,T,hdis,hconn,col,ha0,has,hbs,hcs⟩ :=
    sphere_rope_geometry_v2 G ho u t ht hrope
  let C := A.append (B.append D)
  let S : Set V := {x | x ∈ C.support ∨ x ∈ T}
  let H := G.induce S
  have hSA : ∀ x ∈ A.support, x ∈ S := by
    intro x hx; exact Or.inl (by simp only [C,Walk.mem_support_append_iff]; exact Or.inl hx)
  have hSB : ∀ x ∈ B.support, x ∈ S := by
    intro x hx; exact Or.inl (by simp only [C,Walk.mem_support_append_iff]; exact Or.inr (Or.inl hx))
  have hSD : ∀ x ∈ D.support, x ∈ S := by
    intro x hx; exact Or.inl (by simp only [C,Walk.mem_support_append_iff]; exact Or.inr (Or.inr hx))
  let a' : S := ⟨a,hSA a A.start_mem_support⟩
  let b' : S := ⟨b,hSB b B.start_mem_support⟩
  let c' : S := ⟨c,hSD c D.start_mem_support⟩
  let A' : H.Walk a' b' := A.induce S hSA
  let B' : H.Walk b' c' := B.induce S hSB
  let D' : H.Walk c' a' := D.induce S hSD
  let C' := A'.append (B'.append D')
  have hmap : C'.map (Embedding.induce S).toHom = C := by
    simp only [C',A',B',D',C,Walk.map_append,Walk.map_induce]
    rfl
  have hmapSupport : C'.support.map Subtype.val = C.support := by
    calc
      C'.support.map Subtype.val =
          (C'.map (Embedding.induce S).toHom).support := by
        simpa [Embedding.coe_toHom, Embedding.induce, Embedding.comap_apply] using
          (Walk.support_map (Embedding.induce S : H ↪g G).toHom C').symm
      _ = C.support := congrArg Walk.support hmap
  have hsupport (x : S) : x ∈ C'.support ↔ x.val ∈ C.support := by
    rw [← hmapSupport, List.mem_map]
    constructor
    · intro hx; exact ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,he⟩
      exact (Subtype.ext he) ▸ hy
  have hcy' : C'.IsCycle := by
    apply (Walk.map_isCycle_iff_of_injective (f := (Embedding.induce S).toHom)
      Subtype.val_injective).mp
    rw [hmap]
    exact hcy
  have hind' : C'.toSubgraph.IsInduced := by
    have hci : ∀ x ∈ C.support, x ∈ S := fun x hx => Or.inl hx
    have hce : C' = C.induce S hci := by
      apply Walk.map_injective_of_injective (f := (Embedding.induce S).toHom) Subtype.val_injective
      rw [hmap,Walk.map_induce]
    rw [hce]
    exact walk_induce_isInduced C S hci hind
  let T' : Set S := {x | x.val ∈ T}
  let e : H.induce T' ≃g G.induce T :=
    { toFun := fun z => ⟨z.val.val,z.property⟩
      invFun := fun z => ⟨⟨z.val,Or.inr z.property⟩,z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro x y; rfl }
  let col' : (H.induce T').Coloring (Fin 2) := col.comp e.toHom
  have hat {r : V} (hr : r ∈ S) (h : ∃ z : T,col z = 1 ∧ G.Adj z.val r) :
      ∃ z : T',col' z = 1 ∧ H.Adj z.val ⟨r,hr⟩ := by
    obtain ⟨z,hz,hzr⟩ := h
    have hcol : col' (e.symm z) = col z := by
      change col (e (e.symm z)) = col z
      rw [e.apply_symm_apply]
    exact ⟨e.symm z, hcol.trans hz, hzr⟩
  refine ⟨S,inferInstance,H,is_t_minor.delete (is_t_minor.refl G) S,
    a',b',c',A',B',D',?_,?_,?_,hcy',hind',T',?_,?_,?_,col',?_,
    hat a'.property has,hat b'.property hbs,hat c'.property hcs⟩
  · simpa only [A',walk_induce_length] using ha
  · simpa only [B',walk_induce_length] using hb
  · simpa only [D',walk_induce_length] using hd
  · intro x hx hc; exact hdis x.val hx ((hsupport x).mp hc)
  · intro x; exact x.property.imp_left ((hsupport x).mpr)
  · exact hconn.map e.symm.toHom e.symm.surjective
  · intro z hz r hr
    exact ha0 (e z) hz r.val ((hsupport r).mp hr)

end TPerfect.Internal
end
