module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The stable-set bound on an odd cycle used in the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Every stable set meets a cycle of length `2 * ℓ + 1` in at most `ℓ` vertices. -/
theorem marcus_cycle_stable_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    {v : V} (C : G.Walk v v) (hC : C.IsCycle)
    (hlen : C.length = 2 * ℓ + 1) (S : Set V) (hS : G.IsIndepSet S) :
    (S ∩ {w | w ∈ C.support}).ncard ≤ ℓ := by
  classical
  let f : Fin (2 * ℓ + 1) → V := fun i => C.getVert i.val
  let A : Finset (Fin (2 * ℓ + 1)) := Finset.univ.filter (fun i => f i ∈ S)
  let e := finRotate (2 * ℓ + 1)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact hC.getVert_injOn' (by have := i.isLt; simp only [Set.mem_ofPred_eq]; omega)
      (by have := j.isLt; simp only [Set.mem_ofPred_eq]; omega) hij
  have hadj (i : Fin (2 * ℓ + 1)) : G.Adj (f i) (f (e i)) := by
    obtain ⟨k, hk⟩ := i
    by_cases h : k < 2 * ℓ
    · change G.Adj (C.getVert k) (C.getVert (finRotate (2 * ℓ + 1) ⟨k, hk⟩).val)
      rw [finRotate_of_lt h]
      exact C.adj_getVert_succ (by omega)
    · have heq : k = 2 * ℓ := by omega
      subst k
      change G.Adj (C.getVert (2 * ℓ))
        (C.getVert (finRotate (2 * ℓ + 1) ⟨2 * ℓ, hk⟩).val)
      rw [finRotate_last']
      have ha := C.adj_getVert_succ (i := 2 * ℓ) (by omega)
      simpa only [← hlen, C.getVert_length, C.getVert_zero] using ha
  have hd : Disjoint A (A.image e) := by
    apply Finset.disjoint_left.mpr
    intro i hi he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
    have hiS : f (e j) ∈ S := (Finset.mem_filter.mp hi).2
    have hjS : f j ∈ S := (Finset.mem_filter.mp hj).2
    exact hS hjS hiS (hadj j).ne (hadj j)
  have hcount : 2 * A.card ≤ 2 * ℓ + 1 := by
    have h := Finset.card_le_card (Finset.subset_univ (A ∪ A.image e))
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ e.injective,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  have hvertices : (↑(A.image f) : Set V) = S ∩ {w | w ∈ C.support} := by
    ext w
    simp only [Finset.mem_coe, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨(Finset.mem_filter.mp hi).2, ?_⟩
      exact C.mem_support_iff_exists_getVert.mpr ⟨i.val, rfl, by have := i.isLt; omega⟩
    · rintro ⟨hwS, hwC⟩
      obtain ⟨k, hkw, hk⟩ := C.mem_support_iff_exists_getVert.mp hwC
      by_cases h : k < 2 * ℓ + 1
      · apply Finset.mem_image.mpr
        refine ⟨⟨k, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hkw⟩
        change C.getVert k ∈ S
        rw [hkw]
        exact hwS
      · have heq : k = C.length := by omega
        have hvw : v = w := by simpa only [heq, C.getVert_length] using hkw
        apply Finset.mem_image.mpr
        refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · change C.getVert 0 ∈ S
          rw [C.getVert_zero, hvw]
          exact hwS
        · exact C.getVert_zero.trans hvw
  rw [← hvertices, Set.ncard_coe_finset, Finset.card_image_of_injective _ hf]
  omega

end TPerfect.Internal
