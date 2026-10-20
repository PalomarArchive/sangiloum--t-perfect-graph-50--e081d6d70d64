module
public import TPerfect.RopeSetting
public import TPerfect.ExtensionSetting

/-! The extension setting contained in a rope setting (the source manuscript). -/

public section
namespace TPerfect.Internal

/-- The component above the covering level and its first anchor form an extension setting. -/
theorem rope_setting_extension {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (hrope : TPerfect.is_rope_setting G X o s Cstar Bstar q1) :
    TPerfect.covers G Bstar Cstar ∧ q1 ∉ Cstar ∧
      (G.induce (Cstar ∪ {q1})).Connected ∧
      TPerfect.is_extension_setting G Bstar Cstar q1 := by
  classical
  let L : ℕ → Set V := fun i =>
    Subtype.val '' {v : X | (G.induce X).dist o v = i}
  obtain ⟨hodd, hX, _, ⟨D, hD⟩, hB, hq, c, hc, hqc⟩ := hrope
  have hCL : Cstar ⊆ L (s + 1) := by
    intro v hv
    rw [← hD] at hv
    obtain ⟨w, _, rfl⟩ := hv
    exact w.property
  have hdisj : Disjoint Bstar Cstar := by
    apply Set.disjoint_left.mpr
    intro v hvB hvC
    rw [hB] at hvB
    obtain ⟨b, hb, hbv⟩ := hvB
    obtain ⟨d, hd, hdv⟩ := hCL hvC
    have hbd : b = d := Subtype.ext (hbv.trans hdv.symm)
    change (G.induce X).dist o b = s at hb
    change (G.induce X).dist o d = s + 1 at hd
    rw [hbd] at hb
    omega
  have hcover : TPerfect.covers G Bstar Cstar := by
    refine ⟨hdisj, ?_⟩
    intro v hv
    obtain ⟨d, hd, rfl⟩ := hCL hv
    change (G.induce X).dist o d = s + 1 at hd
    obtain ⟨p, hp⟩ := hX.exists_walk_length_eq_dist d o
    rw [SimpleGraph.dist_comm, hd] at hp
    cases p with
    | nil => simp only [SimpleGraph.Walk.length_nil] at hp; omega
    | @cons _ b _ hdb p =>
      have hb : (G.induce X).dist o b = s := by
        have hl : (G.induce X).dist o b ≤ p.length := by
          simpa only [SimpleGraph.dist_comm] using (G.induce X).dist_le p
        have hu := SimpleGraph.Adj.diff_dist_adj (u := o) hdb
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      refine ⟨b.val, ?_, hdb.symm⟩
      rw [hB]
      exact ⟨b, hb, rfl⟩
  have hqC : q1 ∉ Cstar := fun h => Set.disjoint_left.mp hdisj hq h
  have hC : (G.induce Cstar).Connected := by
    let C := Subtype.val '' D.supp
    let f : D.supp → C := fun x =>
      ⟨x.val.val, Set.mem_image_of_mem Subtype.val x.property⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : C => z.val) h))
      · intro y
        obtain ⟨x, hx, hxy⟩ := y.property
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let e : D.toSimpleGraph ≃g G.induce C :=
      { Equiv.ofBijective f hf with map_rel_iff' := by intro a b; rfl }
    have hconnected := e.connected_iff.mp D.connected_toSimpleGraph
    change (G.induce (Subtype.val '' D.supp)).Connected at hconnected
    rw [hD] at hconnected
    exact hconnected
  have hCq : (G.induce (Cstar ∪ {q1})).Connected :=
    SimpleGraph.connected_induce_union hC.preconnected
      SimpleGraph.Preconnected.of_subsingleton hc (Set.mem_singleton q1) hqc.symm
  exact ⟨hcover, hqC, hCq, hodd, hqC, hcover, hCq⟩

end TPerfect.Internal
