module

public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! Distance bookkeeping in Closing, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Moving a vertex across an edge loses at most one unit of ambient extended distance. -/
theorem closing_adjacent_distance_lower {V : Type*} (G : SimpleGraph V)
    (q b v : V) (n : ℕ) (hbv : G.Adj b v)
    (hfar : ((n + 1 : ℕ) : ℕ∞) ≤ G.edist q v) :
    (n : ℕ∞) ≤ G.edist q b := by
  apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
  calc
    (n : ℕ∞) + 1 = ((n + 1 : ℕ) : ℕ∞) := by simp
    _ ≤ G.edist q v := hfar
    _ ≤ G.edist q b + G.edist b v := G.edist_triangle
    _ = G.edist q b + 1 := by rw [G.edist_eq_one_iff_adj.mpr hbv]

/-- The actual covering and return endpoints have the distance and nonedge
properties used in Closing. No finite-distance assumption is needed. -/
theorem closing_distance_bounds {V : Type*} (G : SimpleGraph V)
    (q : Fin 5 → V) (BB : Finset V) (b a2 a1 : V)
    (hb : b ∈ BB)
    (hBBfar : ∀ z ∈ BB, ∀ i : Fin 5, (5 : ℕ∞) ≤ G.edist (q i) z)
    (hsep : ∀ i j : Fin 5, i < j → (6 : ℕ∞) ≤ G.edist (q i) (q j))
    (ha2b : G.Adj a2 b) (ha1q : G.Adj a1 (q 0)) :
    (∀ i : Fin 5, (4 : ℕ∞) ≤ G.edist (q i) a2) ∧
    (∀ i : Fin 4, (5 : ℕ∞) ≤ G.edist (q i.succ) a1) ∧
    a1 ≠ a2 ∧ ¬ G.Adj a1 a2 ∧ ¬ G.Adj a2 (q 0) ∧
    (∀ z ∈ BB, ¬ G.Adj a1 z) := by
  have h2 : ∀ i : Fin 5, (4 : ℕ∞) ≤ G.edist (q i) a2 := fun i =>
    closing_adjacent_distance_lower G (q i) a2 b 4 ha2b (hBBfar b hb i)
  have h1 : ∀ i : Fin 4, (5 : ℕ∞) ≤ G.edist (q i.succ) a1 := by
    intro i
    apply closing_adjacent_distance_lower G (q i.succ) a1 (q 0) 5 ha1q
    rw [G.edist_comm]
    exact hsep 0 i.succ (by change 0 < i.val + 1; omega)
  have hqa1 : G.edist (q 0) a1 = 1 := G.edist_eq_one_iff_adj.mpr ha1q.symm
  have hneq : a1 ≠ a2 := by
    intro h
    have hd := h2 0
    rw [← h, hqa1] at hd
    norm_num at hd
  have hnon : ¬ G.Adj a1 a2 := by
    intro h
    have hd : G.edist (q 0) a2 ≤ 2 := by
      calc
        G.edist (q 0) a2 ≤ G.edist (q 0) a1 + G.edist a1 a2 := G.edist_triangle
        _ = 2 := by rw [hqa1, G.edist_eq_one_iff_adj.mpr h]; norm_num
    have hf := h2 0
    exact (by norm_num : ¬ (4 : ℕ∞) ≤ 2) (hf.trans hd)
  have hnonq : ¬ G.Adj a2 (q 0) := by
    intro h
    have hd := h2 0
    rw [G.edist_eq_one_iff_adj.mpr h.symm] at hd
    norm_num at hd
  refine ⟨h2, h1, hneq, hnon, hnonq, ?_⟩
  intro z hz haz
  have hd : G.edist (q 0) z ≤ 2 := by
    calc
      G.edist (q 0) z ≤ G.edist (q 0) a1 + G.edist a1 z := G.edist_triangle
      _ = 2 := by rw [hqa1, G.edist_eq_one_iff_adj.mpr haz]; norm_num
  exact (by norm_num : ¬ (5 : ℕ∞) ≤ 2) ((hBBfar z hz 0).trans hd)

end TPerfect.Internal
end
