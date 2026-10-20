/- Copyright (c) 2026. All rights reserved. -/
module

public import TPerfect.RopeSetting
public import TPerfect.ExtensionSetting
import TPerfect.Internal.RopeSecondHalving
import TPerfect.Internal.RopeSettingExtension

/-! The initial rope and extension settings, from the source manuscript. -/

public section

namespace TPerfect.Internal

/-- Choose the initial settings inside a chromatic component, with the same
high-chromatic component and anchor in both settings. -/
theorem rope_initial_settings {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V)
    (ho : TPerfect.OddGirthAtLeast G 15)
    (hχ : 23 ≤ (G.induce X).chromaticNumber.toNat) :
    ∃ Y : Set V, Y ⊆ X ∧
      (∃ CY : (G.induce X).ConnectedComponent, Subtype.val '' CY.supp = Y) ∧
      (G.induce Y).chromaticNumber = (G.induce X).chromaticNumber ∧
      ∃ o : Y, ∃ s : ℕ, ∃ Cstar Bstar : Set V, ∃ q1 : V,
        12 ≤ (G.induce Cstar).chromaticNumber.toNat ∧
        TPerfect.is_rope_setting G Y o s Cstar Bstar q1 ∧
        TPerfect.is_extension_setting G Bstar Cstar q1 := by
  classical
  obtain ⟨Y, hYX, hCY, hY, hYχ, o, j, s, _, _, hs, _, Cstar, hD, hCχ⟩ :=
    rope_second_halving G X ho hχ
  let L : ℕ → Set V := fun i =>
    Subtype.val '' {v : Y | (G.induce Y).dist o v = i}
  obtain ⟨D, hDC⟩ := hD
  obtain ⟨c, hc⟩ := D.nonempty_supp
  have hcC : c.val ∈ Cstar := by
    rw [← hDC]
    exact Set.mem_image_of_mem Subtype.val hc
  obtain ⟨d, hd, hdc⟩ := c.property
  change (G.induce Y).dist o d = s + 1 at hd
  obtain ⟨p, hp⟩ := hY.exists_walk_length_eq_dist d o
  rw [SimpleGraph.dist_comm, hd] at hp
  cases p with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hp; omega
  | @cons _ b _ hdb p =>
    have hb : (G.induce Y).dist o b = s := by
      have hl : (G.induce Y).dist o b ≤ p.length := by
        simpa only [SimpleGraph.dist_comm] using (G.induce Y).dist_le p
      have hu := SimpleGraph.Adj.diff_dist_adj (u := o) hdb
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
    have hrope : TPerfect.is_rope_setting G Y o s Cstar (L s) b.val := by
      refine ⟨ho, hY, hs, ⟨D, hDC⟩, rfl, ⟨b, hb, rfl⟩, c.val, hcC, ?_⟩
      rw [← hdc]
      exact hdb.symm
    exact ⟨Y, hYX, hCY, hYχ, o, s, Cstar, L s, b.val, hCχ, hrope,
      (rope_setting_extension G Y o s Cstar (L s) b.val hrope).2.2.2⟩

end TPerfect.Internal
end
