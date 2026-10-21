module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Lattice.Fold
import TPerfect.Internal.HalvingLevelAdjacency

/-! Reusing one palette for each parity of distance levels, from the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Every distance level outside the finite cardinality cutoff is empty. -/
theorem halving_level_chromaticNumber_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (v : V) (i : ℕ)
    (hi : Fintype.card V ≤ i) :
    (G.induce {x | G.dist v x = i}).chromaticNumber = 0 := by
  have hdist (x : V) : G.dist v x < Fintype.card V := by
    obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist v x
    rw [← hlen]
    exact hp.length_lt
  let : IsEmpty {x : V | G.dist v x = i} := ⟨fun x => by
    have hx := hdist x.val
    have hxi := x.property
    change G.dist v x.val = i at hxi
    omega⟩
  exact SimpleGraph.chromaticNumber_eq_zero_of_isEmpty

/-- The chromatic number is bounded by the sum of the even- and odd-level maxima. -/
theorem halving_parity_colouring {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (v : V) :
    let L : ℕ → Set V := fun i => {x | G.dist v x = i}
    let E := ((Finset.range (Fintype.card V)).filter fun i => Even i).sup
      (fun i => (G.induce (L i)).chromaticNumber)
    let O := ((Finset.range (Fintype.card V)).filter fun i => Odd i).sup
      (fun i => (G.induce (L i)).chromaticNumber)
    G.chromaticNumber ≤ E + O := by
  classical
  dsimp only
  let L : ℕ → Set V := fun i => {x | G.dist v x = i}
  let E := ((Finset.range (Fintype.card V)).filter fun i => Even i).sup
    (fun i => (G.induce (L i)).chromaticNumber)
  let O := ((Finset.range (Fintype.card V)).filter fun i => Odd i).sup
    (fun i => (G.induce (L i)).chromaticNumber)
  change G.chromaticNumber ≤ E + O
  have hdist (x : V) : G.dist v x < Fintype.card V := by
    obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist v x
    rw [← hlen]
    exact hp.length_lt
  have hbound (i : ℕ) : (G.induce (L i)).chromaticNumber ≤ (Fintype.card V : ℕ∞) := by
    exact ((G.induce (L i)).colorable_of_fintype.mono (Fintype.card_subtype_le _)).chromaticNumber_le
  have hE : E ≠ ⊤ := by
    have hb : E ≤ (Fintype.card V : ℕ∞) := Finset.sup_le fun i _ => hbound i
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) hb
  have hO : O ≠ ⊤ := by
    have hb : O ≤ (Fintype.card V : ℕ∞) := Finset.sup_le fun i _ => hbound i
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) hb
  have even_colorable (i : ℕ) (hi : i < Fintype.card V) (he : Even i) :
      (G.induce (L i)).Colorable E.toNat := by
    apply (G.induce (L i)).colorable_chromaticNumber_of_fintype.mono
    exact ENat.toNat_le_toNat (Finset.le_sup (f := fun i => (G.induce (L i)).chromaticNumber)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, he⟩)) hE
  have odd_colorable (i : ℕ) (hi : i < Fintype.card V) (ho : Odd i) :
      (G.induce (L i)).Colorable O.toNat := by
    apply (G.induce (L i)).colorable_chromaticNumber_of_fintype.mono
    exact ENat.toNat_le_toNat (Finset.le_sup (f := fun i => (G.induce (L i)).chromaticNumber)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ho⟩)) hO
  let ce (i : ℕ) (hi : i < Fintype.card V) (he : Even i) :=
    (even_colorable i hi he).some
  let co (i : ℕ) (hi : i < Fintype.card V) (ho : Odd i) :=
    (odd_colorable i hi ho).some
  let color (x : V) : Fin E.toNat ⊕ Fin O.toNat :=
    if he : Even (G.dist v x) then
      Sum.inl (ce (G.dist v x) (hdist x) he ⟨x, rfl⟩)
    else Sum.inr (co (G.dist v x) (hdist x) (Nat.not_even_iff_odd.mp he) ⟨x, rfl⟩)
  have color_even (i : ℕ) (hi : i < Fintype.card V) (he : Even i)
      (x : V) (hx : G.dist v x = i) :
      color x = Sum.inl (ce i hi he ⟨x, hx⟩) := by
    subst i
    simp only [color, dite_eq_left he]
  have color_odd (i : ℕ) (hi : i < Fintype.card V) (ho : Odd i)
      (x : V) (hx : G.dist v x = i) :
      color x = Sum.inr (co i hi ho ⟨x, hx⟩) := by
    subst i
    simp only [color, dite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  have same_level (x y : V) (hxy : G.Adj x y)
      (hpar : G.dist v x % 2 = G.dist v y % 2) : G.dist v y = G.dist v x := by
    by_contra hne
    have hsep : 2 ≤ Nat.dist (G.dist v x) (G.dist v y) := by
      unfold Nat.dist
      omega
    exact (halving_level_adjacency G hconn v).2 _ _ hsep x rfl y rfl hxy
  let c : G.Coloring (Fin E.toNat ⊕ Fin O.toNat) := SimpleGraph.Coloring.mk color (by
    intro x y hxy heq
    by_cases hx : Even (G.dist v x) <;> by_cases hy : Even (G.dist v y)
    · have hlev := same_level x y hxy (by
        rw [Nat.even_iff] at hx hy
        omega)
      rw [color_even _ (hdist x) hx x rfl, color_even _ (hdist x) hx y hlev] at heq
      exact (ce (G.dist v x) (hdist x) hx).valid
        (show (G.induce (L (G.dist v x))).Adj ⟨x, rfl⟩ ⟨y, hlev⟩ from hxy)
        (Sum.inl.inj heq)
    · simp only [color, dite_eq_left hx, dite_eq_right hy, Sum.inl_ne_inr] at heq
    · simp only [color, dite_eq_right hx, dite_eq_left hy, Sum.inr_ne_inl] at heq
    · have hlev := same_level x y hxy (by
        rw [Nat.even_iff] at hx hy
        omega)
      have ho := Nat.not_even_iff_odd.mp hx
      rw [color_odd _ (hdist x) ho x rfl, color_odd _ (hdist x) ho y hlev] at heq
      exact (co (G.dist v x) (hdist x) ho).valid
        (show (G.induce (L (G.dist v x))).Adj ⟨x, rfl⟩ ⟨y, hlev⟩ from hxy)
        (Sum.inr.inj heq))
  have hc : G.Colorable (E.toNat + O.toNat) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using c.colorable
  have hb := hc.chromaticNumber_le
  simpa only [Nat.cast_add, ENat.natCast_toNat hE, ENat.natCast_toNat hO] using hb

end TPerfect.Internal
end
