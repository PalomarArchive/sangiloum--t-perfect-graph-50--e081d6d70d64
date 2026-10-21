module

public import TPerfect.Internal.JointOddNeighbours
import TPerfect.Internal.JointComponentAnchors
import TPerfect.Internal.JointGlobalPalette

/-! The joint block and ball lemma, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- A connected induced graph of chromatic number at least c+1 has a deletion
component whose part outside an adjacent W vertex's ambient ball needs c colours. -/
theorem joint {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k c : ℤ) (hk : 5 ≤ k) (hc : 2 ≤ c)
    (hodd : OddGirthAtLeast G (2*k+3).toNat)
    (S : Set V) (hconn : (G.induce S).Connected)
    (W : Set S) (hne : W.Nonempty) (hind : (G.induce S).IsIndepSet W)
    (heven : ∀ a b : W, ∃ p : G.Walk a.val.val b.val.val,
      Even p.length ∧ p.length ≤ 4)
    (hchi : ((c+1).toNat : ℕ∞) ≤ (G.induce S).chromaticNumber) :
    let R := (G.induce S).induce Wᶜ
    ∃ K : R.ConnectedComponent, ∃ q : W,
      (∃ z : ↥(Wᶜ), z ∈ K.supp ∧ G.Adj q.val.val z.val.val) ∧
      (c.toNat : ℕ∞) ≤
        (R.induce {z | z ∈ K.supp ∧
          z.val.val ∉ closedBall G q.val.val k.toNat}).chromaticNumber := by
  classical
  let R := (G.induce S).induce Wᶜ
  dsimp only
  by_contra hnone
  obtain ⟨q, hq⟩ :=
    (joint_component_anchors G c hc S hconn W hne hind hchi).2.2
  have hex (K : R.ConnectedComponent) :
      Nonempty ((R.induce {z | z ∈ K.supp ∧
        z.val.val ∉ closedBall G (q K).val.val k.toNat}).Coloring
          (Fin (c-1).toNat)) := by
    let J := R.induce {z | z ∈ K.supp ∧
      z.val.val ∉ closedBall G (q K).val.val k.toNat}
    have hnot : ¬ (c.toNat : ℕ∞) ≤ J.chromaticNumber := by
      intro hf
      exact hnone ⟨K, q K, hq K, hf⟩
    have hlt : J.chromaticNumber < (c.toNat : ℕ∞) := lt_of_not_ge hnot
    have hsucc : c.toNat = (c-1).toNat + 1 := by omega
    rw [hsucc, Nat.cast_add, Nat.cast_one] at hlt
    have hle : J.chromaticNumber ≤ ((c-1).toNat : ℕ∞) :=
      (ENat.lt_add_one_iff (ENat.natCast_ne_top _)).mp hlt
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  let far := fun K => Classical.choice (hex K)
  obtain ⟨F, _⟩ := joint_global_palette G k c hk hc hodd S W hind heven q hq far
  have hle : ((c+1).toNat : ℕ∞) ≤ (c.toNat : ℕ∞) :=
    hchi.trans (SimpleGraph.Colorable.chromaticNumber_le
      (show (G.induce S).Colorable c.toNat from ⟨F⟩))
  have hnat : (c+1).toNat ≤ c.toNat := by exact_mod_cast hle
  omega

end TPerfect.Internal
