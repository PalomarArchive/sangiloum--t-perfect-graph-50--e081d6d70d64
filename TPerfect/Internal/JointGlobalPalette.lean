module

public import TPerfect.Internal.JointOddNeighbours
import TPerfect.Internal.JointComponentPalette

/-! Gluing the component palettes and the common W colour, the source manuscript. -/

public section
namespace TPerfect.Internal

/-- Under the proof-local far-colouring supposition, glue the component recipes
and give every vertex of W the same colour determined by the radius parity. -/
theorem joint_global_palette {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k c : ℤ) (hk : 5 ≤ k) (hc : 2 ≤ c)
    (hodd : OddGirthAtLeast G (2*k+3).toNat)
    (S : Set V) (W : Set S) (hind : (G.induce S).IsIndepSet W)
    (heven : ∀ a b : W, ∃ p : G.Walk a.val.val b.val.val,
      Even p.length ∧ p.length ≤ 4)
    (q : ((G.induce S).induce Wᶜ).ConnectedComponent → W)
    (hq : ∀ K, ∃ z : ↥(Wᶜ), z ∈ K.supp ∧ G.Adj (q K).val.val z.val.val) :
    let R := (G.induce S).induce Wᶜ
    ∀ _far : (K : R.ConnectedComponent) →
      (R.induce {z | z ∈ K.supp ∧
        z.val.val ∉ closedBall G (q K).val.val k.toNat}).Coloring
          (Fin (c-1).toNat),
    ∃ F : (G.induce S).Coloring (Fin c.toNat),
      ∀ w : W, (F w.val).val =
        if k.toNat % 2 = 1 then 0 else c.toNat-1 := by
  classical
  let R := (G.induce S).induce Wᶜ
  dsimp only
  intro far
  choose f hf using fun K =>
    joint_component_palette G k c hk hc hodd S W K (q K) (hq K) (far K)
  let rcol : R.Coloring (Fin c.toNat) := R.homOfConnectedComponents f
  let wcolour : Fin c.toNat :=
    if k.toNat % 2 = 1 then ⟨0, by omega⟩ else ⟨c.toNat-1, by omega⟩
  have boundary (w : W) (z : ↥(Wᶜ)) (hwz : G.Adj w.val.val z.val.val) :
      wcolour ≠ rcol z := by
    let K := R.connectedComponentMk z
    have hz : z ∈ K.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    obtain ⟨hd, _, hb⟩ :=
      joint_odd_neighbours G k hk hodd S W heven K (q K) (hq K) z hz ⟨w, hwz⟩
    have hdmod := Nat.odd_iff.mp hd
    change wcolour ≠ f K ⟨z, hz⟩
    intro heq
    have hv := congrArg Fin.val heq
    by_cases hkodd : k.toNat % 2 = 1
    · have hp := (hf K).1 ⟨z, hz⟩ hb (hdmod.trans hkodd.symm)
      simp only [wcolour, ite_eq_left hkodd] at hv
      omega
    · have hp := (hf K).2.1 ⟨z, hz⟩ hb (by
        change G.dist (q K).val.val z.val.val % 2 ≠ k.toNat % 2
        omega)
      simp only [wcolour, ite_eq_right hkodd] at hv
      omega
  let colour : S → Fin c.toNat := fun x =>
    if hx : x ∈ W then wcolour else rcol ⟨x, hx⟩
  have valid {x y : S} (hxy : (G.induce S).Adj x y) : colour x ≠ colour y := by
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
    · exact False.elim (((G.induce S).isIndepSet_iff.mp hind) hx hy hxy.ne hxy)
    · simpa only [colour, dite_eq_left hx, dite_eq_right hy] using boundary ⟨x, hx⟩ ⟨y, hy⟩ hxy
    · simpa only [colour, dite_eq_right hx, dite_eq_left hy] using
        (boundary ⟨y, hy⟩ ⟨x, hx⟩ hxy.symm).symm
    · simpa only [colour, dite_eq_right hx, dite_eq_right hy] using
        rcol.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy
  refine ⟨SimpleGraph.Coloring.mk colour valid, ?_⟩
  intro w
  change (colour w.val).val = _
  simp only [colour, dite_eq_left w.property, wcolour]
  split <;> rfl

end TPerfect.Internal
