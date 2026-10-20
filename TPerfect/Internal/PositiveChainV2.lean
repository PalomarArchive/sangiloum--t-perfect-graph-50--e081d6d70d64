module
public import TPerfect.Extension
public import TPerfect.PositivePartialRopeV2
import TPerfect.Internal.OddClosedWalk

/-! Disjointness and cross-edge exclusion for positive-segment chaining. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem walk_length_two_of_edist_le_two {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≤ 2) (hne : u ≠ v) (hna : ¬ G.Adj u v) :
    ∃ p : G.Walk u v, p.length = 2 := by
  obtain ⟨k, hk, hkle⟩ := (ENat.le_coe_iff (k := 2)).mp h
  have hk0 : k ≠ 0 := by
    intro hh
    exact hne (edist_eq_zero_iff.mp (hk.trans (by simp [hh])))
  have hk1 : k ≠ 1 := by
    intro hh
    exact hna (edist_eq_one_iff_adj.mp (hk.trans (by simp [hh])))
  have hk2 : k = 2 := by omega
  subst k
  exact exists_walk_of_edist_eq_coe hk

private theorem not_adj_of_radius_two_nonadj {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hg : OddGirthAtLeast G 15) {a b z : V}
    (ha : G.edist a z ≤ 2) (hb : G.edist b z ≤ 2)
    (haz : a ≠ z) (hbz : b ≠ z) (hna : ¬ G.Adj a z) (hnb : ¬ G.Adj b z) :
    ¬ G.Adj a b := by
  intro hab
  obtain ⟨p, hp⟩ := walk_length_two_of_edist_le_two ha haz hna
  obtain ⟨r, hr⟩ := walk_length_two_of_edist_le_two hb hbz hnb
  let w := Walk.cons hab (r.append p.reverse)
  have hw : w.length = 5 := by simp only [w, Walk.length_cons, Walk.length_append,
    Walk.length_reverse, hp, hr]
  have ho : Odd w.length := by rw [hw]; decide
  obtain ⟨u, c, hc, hoc, hle⟩ := exists_odd_cycle_le_of_odd_closed_walk G w ho
  have hg' := hg u c hc hoc
  omega

/-- An internal vertex on an induced path has a path neighbour not adjacent to its end. -/
private theorem exists_path_neighbor_not_adj_end {V : Type*} {G : SimpleGraph V}
    {u v y : V} (p : G.Walk u v) (hp : p.IsPath) (hind : p.toSubgraph.IsInduced)
    (hy : y ∈ p.support) (hyu : y ≠ u) (hyv : y ≠ v) :
    ∃ z ∈ p.support, G.Adj y z ∧ ¬ G.Adj z v := by
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hi0 : i ≠ 0 := by intro h; subst i; simp only [Walk.getVert_zero] at hi; exact hyu hi.symm
  have hiend : i < p.length := by
    have hne : i ≠ p.length := by intro h; subst i; simp only [Walk.getVert_length] at hi; exact hyv hi.symm
    omega
  let a := p.getVert (i - 1)
  let b := p.getVert (i + 1)
  have ham : a ∈ p.support := p.getVert_mem_support _
  have hbm : b ∈ p.support := p.getVert_mem_support _
  have hya : p.toSubgraph.Adj y a := by
    have hh := (p.toSubgraph_adj_getVert (show i - 1 < p.length by omega)).symm
    simpa only [show i - 1 + 1 = i by omega, hi] using hh
  have hyb : p.toSubgraph.Adj y b := by simpa only [hi] using p.toSubgraph_adj_getVert hiend
  have hab : a ≠ b := by
    intro h
    have hh := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) h
    omega
  by_cases hav : G.Adj a v
  · refine ⟨b, hbm, hyb.adj_sub, ?_⟩
    intro hbv
    have ha' := hind (p.mem_verts_toSubgraph.mpr ham) p.end_mem_verts_toSubgraph hav
    have hb' := hind (p.mem_verts_toSubgraph.mpr hbm) p.end_mem_verts_toSubgraph hbv
    have hn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have ha'' : a ∈ p.toSubgraph.neighborSet v := ha'.symm
    have hb'' : b ∈ p.toSubgraph.neighborSet v := hb'.symm
    rw [hp.neighborSet_toSubgraph_endpoint hn] at ha'' hb''
    exact hab (ha''.trans hb''.symm)
  · exact ⟨a, ham, hya.adj_sub, hav⟩

/-- The covering vertex in the cross-edge argument has a neighbour in C on the new path. -/
theorem extension_covering_vertex_neighbor {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B C : Set V} {q : V} {B' C' : Set V} {q' : V}
    {paths : Finset (G.Walk q q')} (hext : is_extension G B C q B' C' q' paths)
    {P : G.Walk q q'} (hP : P ∈ paths) {y : V}
    (hy : y ∈ P.support) (hyB : y ∈ B) (hyfar : y ∉ closedBall G q 4) :
    ∃ c ∈ C, c ∈ P.support ∧ G.Adj y c := by
  classical
  rcases hext with ⟨hsetting, _, _, hq', _, _, _, _, _, hpaths⟩
  rcases hsetting with ⟨hg, _, hcover, _⟩
  rcases hpaths P hP with ⟨hp, hind, _, _, hcarrier, _⟩
  have hBC := hcover.1
  have hyq : y ≠ q := by
    intro h; subst y
    exact hyfar (by simp [closedBall])
  have hyq' : y ≠ q' := by intro h; subst y; exact Set.disjoint_left.mp hBC hyB hq'.1
  by_contra hn
  have hno : ∀ c ∈ C, c ∈ P.support → ¬ G.Adj y c := by
    intro c hc hcp hyc
    exact hn ⟨c, hc, hcp, hyc⟩
  obtain ⟨z, hz, hyz, hzq'⟩ := exists_path_neighbor_not_adj_end P hp hind hy hyq hyq'
  have hzne : z ≠ q := by
    intro h; subst z
    apply hyfar
    change G.edist q y ≤ 4
    rw [edist_eq_one_iff_adj.mpr hyz.symm]
    norm_num
  have hznC : z ∉ C := fun hzC => hno z hzC hz hyz
  have hzB : z ∈ B ∧ G.edist z q' ≤ 2 := by
    rcases hcarrier z hz with (hc | he) | hb
    · exact (hznC hc).elim
    · exact (hzne he).elim
    · exact ⟨hb.1.1, by simpa only [closedBall, Set.mem_setOf_eq, edist_comm] using hb.1.2⟩
  have hyball : G.edist y q' ≤ 2 := by
    rcases hcarrier y hy with (hc | he) | hb
    · exact (Set.disjoint_left.mp hBC hyB hc).elim
    · exact (hyq he).elim
    · simpa only [closedBall, Set.mem_setOf_eq, edist_comm] using hb.1.2
  have hzneq : z ≠ q' := by intro h; subst z; exact Set.disjoint_left.mp hBC hzB.1 hq'.1
  exact not_adj_of_radius_two_nonadj hg hyball hzB.2 hyq' hzneq
    (hno q' hq'.1 P.end_mem_support) hzq' hyz

/-- Old and new paths meet only at the old terminal anchor and have no other cross-edge. -/
theorem positive_chain_v2_separation {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (ρ : {n : ℕ // 1 ≤ n ∧ n ≤ 4})
    (q : Fin (ρ.val + 1) → V)
    (Q : (i : Fin ρ.val) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C B' C' : Set V) (q' : V)
    (paths : Finset (G.Walk (q (Fin.last ρ.val)) q'))
    (hpartial : is_positive_partial_rope_v2 G X o s Cstar Bstar q1 ρ q Q B C)
    (hext : is_extension G B C (q (Fin.last ρ.val)) B' C' q' paths) :
    ∀ P ∈ paths,
      (∀ x, (∃ i h, x ∈ (Q i h).support) → x ∈ P.support → x = q (Fin.last ρ.val)) ∧
      (∀ x, (∃ i h, x ∈ (Q i h).support) → x ≠ q (Fin.last ρ.val) →
        ∀ y ∈ P.support, y ≠ q (Fin.last ρ.val) → ¬ G.Adj x y) := by
  classical
  rcases hpartial with ⟨_, _, _, _, _, _, _, _, _, hP2, _, hP4, _, hP6⟩
  intro P hP
  have hpaths := hext.2.2.2.2.2.2.2.2.2 P hP
  constructor
  · intro x hx hxp
    by_contra hne
    have havoid := hP6.1 x ⟨hx, hne⟩
    rcases hpaths.2.2.1 x hxp with (hc | hb) | he
    · exact havoid (Or.inr hc.1)
    · exact havoid (Or.inl hb.1)
    · exact hne he
  · rintro x ⟨i, h, hx⟩ hxl y hy hyl hxy
    have hynC : y ∉ C := by
      intro hyC
      exact hP2.1 y hyC x ⟨⟨i, h, hx⟩, hxl⟩ hxy.symm
    have hydata : y ∈ B ∧ y ∈ closedBall G q' 2 ∧
        y ∉ closedBall G (q (Fin.last ρ.val)) 4 := by
      rcases hpaths.2.2.2.2.1 y hy with (hc | he) | hb
      · exact (hynC hc).elim
      · exact (hyl he).elim
      · exact ⟨hb.1.1, hb.1.2, hb.2⟩
    have hxball : x ∈ closedBall G (q i.succ) 3 := by
      by_contra hn
      exact hP4 i h y hydata.1 x ⟨hx, hn⟩ hxy.symm
    have hdist : G.edist (q i.succ) y ≤ 4 := calc
      G.edist (q i.succ) y ≤ G.edist (q i.succ) x + G.edist x y := G.edist_triangle
      _ ≤ 3 + 1 := add_le_add hxball (le_of_eq (edist_eq_one_iff_adj.mpr hxy))
      _ = 4 := by norm_num
    by_cases hilast : i.succ = Fin.last ρ.val
    · exact hydata.2.2 (by simpa only [hilast] using hdist)
    · have hi : i.val + 1 < ρ.val := by
        have hne : i.val + 1 ≠ ρ.val := by
          intro he
          exact hilast (Fin.ext he)
        omega
      let j : Fin ρ.val := ⟨i.val + 1, hi⟩
      have hj : j.castSucc = i.succ := Fin.ext rfl
      obtain ⟨c, hc, _, hyc⟩ := extension_covering_vertex_neighbor hext hP hy hydata.1 hydata.2.2
      have hlarge := hP2.2 j c (Or.inl hc)
      rw [hj] at hlarge
      have hsmall : G.edist (q i.succ) c ≤ 5 := calc
        G.edist (q i.succ) c ≤ G.edist (q i.succ) y + G.edist y c := G.edist_triangle
        _ ≤ 4 + 1 := add_le_add hdist (le_of_eq (edist_eq_one_iff_adj.mpr hyc))
        _ = 5 := by norm_num
      have hbad := hlarge.trans hsmall
      norm_num at hbad

end TPerfect.Internal
end
