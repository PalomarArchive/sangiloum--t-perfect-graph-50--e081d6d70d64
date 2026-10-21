module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Component anchors for the joint lemma, the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Deleting the stable set leaves vertices, and every remaining component has
an adjacent vertex in the stable set, with a simultaneous choice of anchors. -/
theorem joint_component_anchors {V : Type*} [Fintype V] (G : SimpleGraph V) (c : ℤ)
    (hc : 2 ≤ c) (S : Set V) (hconn : (G.induce S).Connected)
    (W : Set S) (hne : W.Nonempty) (hind : (G.induce S).IsIndepSet W)
    (hchi : ((c + 1).toNat : ℕ∞) ≤ (G.induce S).chromaticNumber) :
    let H := G.induce S
    let R := H.induce Wᶜ
    Nonempty ↥(Wᶜ) ∧
    (∀ K : R.ConnectedComponent, ∃ q : W, ∃ z : ↥(Wᶜ),
      z ∈ K.supp ∧ H.Adj q.val z.val) ∧
    ∃ q : R.ConnectedComponent → W,
      ∀ K, ∃ z : ↥(Wᶜ), z ∈ K.supp ∧ H.Adj (q K).val z.val := by
  classical
  let H := G.induce S
  let R := H.induce Wᶜ
  have hcomplement : Nonempty ↥(Wᶜ) := by
    by_contra hempty
    have hall (x : S) : x ∈ W := by
      by_contra hx
      exact hempty ⟨⟨x, hx⟩⟩
    have hcolor : H.Colorable 1 := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
      intro a b hab
      exact False.elim (((SimpleGraph.isIndepSet_iff H).mp hind)
        (hall a) (hall b) hab.ne hab)
    have hle : ((c + 1).toNat : ℕ∞) ≤ (1 : ℕ) :=
      hchi.trans hcolor.chromaticNumber_le
    have hnat : (c + 1).toNat ≤ 1 := by exact_mod_cast hle
    omega
  have hanchors : ∀ K : R.ConnectedComponent, ∃ q : W, ∃ z : ↥(Wᶜ),
      z ∈ K.supp ∧ H.Adj q.val z.val := by
    intro K
    by_contra hnone
    obtain ⟨z, hz⟩ := K.nonempty_supp
    obtain ⟨w, hw⟩ := hne
    let P (a : S) : Prop := ∃ ha : a ∈ Wᶜ, (⟨a, ha⟩ : ↥(Wᶜ)) ∈ K.supp
    have hclosed {a b : S} (hab : H.Adj a b) (ha : P a) : P b := by
      obtain ⟨ha, hKa⟩ := ha
      have hb : b ∈ Wᶜ := by
        intro hb
        exact hnone ⟨⟨b, hb⟩, ⟨a, ha⟩, hKa, hab.symm⟩
      have hadj : R.Adj (⟨a, ha⟩ : ↥(Wᶜ)) ⟨b, hb⟩ := hab
      exact ⟨hb, (K.mem_supp_congr_adj hadj).mp hKa⟩
    have hwalk {a b : S} (p : H.Walk a b) : P a → P b := by
      induction p with
      | nil => exact id
      | cons hab p ih => exact fun ha => ih (hclosed hab ha)
    obtain ⟨p⟩ := hconn.preconnected z.val w
    obtain ⟨hwc, _⟩ := hwalk p ⟨z.property, hz⟩
    exact hwc hw
  exact ⟨hcomplement, hanchors, Classical.axiomOfChoice hanchors⟩

end TPerfect.Internal
