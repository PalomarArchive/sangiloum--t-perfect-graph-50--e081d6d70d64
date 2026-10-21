module
public import TPerfect.Internal.TContractionLift
public import TPerfect.Internal.TContractionFacts
public import TPerfect.StableSetPolytope
public section
namespace TPerfect.Internal

private theorem projected_stable {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (S : Set V) (hS : G.IsIndepSet S)
    (hp : ∀ z, G.Adj v z → (v ∉ S → z ∈ S)) :
    (tContraction G v hs).IsIndepSet
      {a | (a = Quotient.mk _ v ∧ v ∉ S) ∨
        ∃ w, w ∈ S ∧ w ≠ v ∧ ¬ G.Adj v w ∧ Quotient.mk _ w = a} := by
  intro a ha b hb hab hedge
  rcases ha with ⟨rfl, hv⟩ | ⟨w, hw, hwv, hvw, rfl⟩
  · rcases hb with ⟨rfl, _⟩ | ⟨z, hz, hzv, hvz, rfl⟩
    · exact hab rfl
    · obtain ⟨t, hvt, htz⟩ := (tContraction_adj_hub_iff G v hs z hzv hvz).mp hedge
      exact hS (hp t hvt hv) hz htz.ne htz
  · rcases hb with ⟨rfl, hv⟩ | ⟨z, hz, hzv, hvz, rfl⟩
    · obtain ⟨t, hvt, htw⟩ := (tContraction_adj_hub_iff G v hs w hwv hvw).mp hedge.symm
      exact hS (hp t hvt hv) hw htw.ne htw
    · have hwz := (tContraction_adj_outside_iff G v hs w z hwv hvw hzv hvz).mp hedge
      exact hS hw hz hwz.ne hwz

/-- Stable-hull membership of the literal lift projects to the actual quotient stable hull. -/
theorem tContraction_mem_stableSetPolytope_of_lift {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) (hs : G.IsIndepSet (G.neighborSet v))
    (x : Quotient (closedStarSetoid G v) → ℝ)
    (hy : tContractionLift G v hs x ∈ stableSetPolytope G) :
    letI := Fintype.ofFinite (Quotient (closedStarSetoid G v))
    x ∈ stableSetPolytope (tContraction G v hs) := by
  classical
  let := Fintype.ofFinite (Quotient (closedStarSetoid G v))
  obtain ⟨ι, fi, z, w, hz, _, hw, hsum, heq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let := fi
  have hz' : ∀ i, ∃ S : Set V, G.IsIndepSet S ∧
      ∀ a, z i a = if a ∈ S then 1 else 0 := fun i => hz ⟨i, rfl⟩
  choose S hS hzS using hz'
  have heval (a : V) : ∑ i, w i * z i a = tContractionLift G v hs x a := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun heq a
  have hbound (i : ι) (a : V) (ha : G.Adj v a) : z i v + z i a ≤ 1 := by
    rw [hzS i v, hzS i a]
    by_cases hv : v ∈ S i <;> by_cases hia : a ∈ S i <;> simp_all
    exact (hS i hv hia ha.ne ha).elim
  have htight (i : ι) (a : V) (ha : G.Adj v a) : z i v + z i a = 1 := by
    have hn : ∀ j, 0 ≤ w j * (1 - (z j v + z j a)) := fun j =>
      mul_nonneg (hw j).le (sub_nonneg.mpr (hbound j a ha))
    have hzero : ∑ j, w j * (1 - (z j v + z j a)) = 0 := by
      simp_rw [mul_sub, mul_one, mul_add]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, heval, heval,
        tContractionLift_spoke G v hs x ha]
      norm_num
    have hi : w i * (1 - (z i v + z i a)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hzero i (Finset.mem_univ i)
    have := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hw i))
    linarith only [this]
  have hpattern (i : ι) (a : V) (ha : G.Adj v a) (hv : v ∉ S i) : a ∈ S i := by
    have ht := htight i a ha
    rw [hzS i v, hzS i a, ite_eq_right hv] at ht
    by_contra hn
    simp [hn] at ht
  let T (i : ι) : Set (Quotient (closedStarSetoid G v)) :=
    {a | (a = Quotient.mk _ v ∧ v ∉ S i) ∨
      ∃ b, b ∈ S i ∧ b ≠ v ∧ ¬ G.Adj v b ∧ Quotient.mk _ b = a}
  let f (i : ι) (a : Quotient (closedStarSetoid G v)) : ℝ := if a ∈ T i then 1 else 0
  have hTv (i : ι) : Quotient.mk (closedStarSetoid G v) v ∈ T i ↔ v ∉ S i := by
    constructor
    · rintro (⟨_, hv⟩ | ⟨b, _, hb, hnb, he⟩)
      · exact hv
      · exact ((closed_star_mk_eq_hub_iff G v b).mp he).elim (fun h => (hb h).elim)
          (fun h => (hnb h).elim)
    · intro hv
      exact Or.inl ⟨rfl, hv⟩
  have hTout (i : ι) (a : V) (hav : a ≠ v) (hna : ¬ G.Adj v a) :
      Quotient.mk (closedStarSetoid G v) a ∈ T i ↔ a ∈ S i := by
    constructor
    · rintro (⟨he, _⟩ | ⟨b, hb, _, _, he⟩)
      · exact ((closed_star_mk_eq_hub_iff G v a).mp he).elim (fun h => (hav h).elim)
          (fun h => (hna h).elim)
      · exact (closed_star_mk_eq_outside_iff G v a hav hna b).mp he ▸ hb
    · intro ha
      exact Or.inr ⟨a, ha, hav, hna, rfl⟩
  have hfv (i : ι) : f i (Quotient.mk _ v) = 1 - z i v := by
    simp only [f, hTv, hzS]
    split_ifs <;> norm_num
  have hfo (i : ι) (a : V) (hav : a ≠ v) (hna : ¬ G.Adj v a) :
      f i (Quotient.mk _ a) = z i a := by
    simp only [f, hTout i a hav hna, hzS]
  change x ∈ convexHull ℝ _
  apply mem_convexHull_of_exists_fintype w f (fun i => (hw i).le) hsum
  · intro i
    exact ⟨T i, projected_stable G v hs (S i) (hS i) (hpattern i), fun _ => by dsimp only [f]; split_ifs <;> rfl⟩
  · funext a
    induction a using Quotient.inductionOn with | h a =>
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a = v ∨ G.Adj v a
    · have he := (closed_star_mk_eq_hub_iff G v a).mpr ha
      rw [he]
      simp_rw [hfv, mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hsum, heval]
      simp only [tContractionLift, ite_true]
      ring
    · push Not at ha
      simp_rw [hfo _ a ha.1 ha.2]
      rw [heval]
      simp only [tContractionLift, ite_eq_right ha.1]

end TPerfect.Internal
end
