module
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-! Actual predecessor leaves attached to the lower ball of a sphere. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem sphere_predecessor {V : Type*} (G : SimpleGraph V) (u z : V)
    (n : ℕ) (hn : 0 < n) (hz : G.edist u z = n) :
    ∃ w, G.Adj w z ∧ G.edist u w = (n - 1 : ℕ) := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (G.edist_comm.trans hz : G.edist z u = n)
  have hd : G.dist u z = n := by simp only [SimpleGraph.dist, hz, ENat.toNat_natCast]
  cases p with
  | nil => simp only [Walk.length_nil] at hp; omega
  | @cons _ w _ ha p =>
    have hb := G.dist_le p
    rw [G.dist_comm] at hb
    have hc := ha.diff_dist_adj (u := u)
    simp only [Walk.length_cons] at hp
    have hw : G.dist u w = n - 1 := by omega
    refine ⟨w, ha.symm, ?_⟩
    rw [← p.reachable.symm.coe_dist_eq_edist, hw]

private theorem sphere_ball_reachable {V : Type*} (G : SimpleGraph V) (u : V)
    (r : ℕ) (A : Set V) (hA : {z | G.edist u z ≤ (r : ℕ∞)} ⊆ A)
    (z : V) (hz : G.edist u z ≤ (r : ℕ∞)) :
    (G.induce A).Reachable ⟨u, hA (by simp)⟩ ⟨z, hA hz⟩ := by
  classical
  have hfin : G.edist u z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r) hz
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hfin
  have hs : ∀ w ∈ p.support, w ∈ A := by
    intro w hw
    apply hA
    exact (G.edist_le (p.takeUntil w hw)).trans
      ((by exact_mod_cast p.length_takeUntil_le_length hw :
        ((p.takeUntil w hw).length : ℕ∞) ≤ p.length).trans (hp ▸ hz))
  exact ⟨p.induce A hs⟩

/-- Two actual predecessors of five mutually distant sphere vertices form leaves
in a connected induced carrier with the lower ball. -/
theorem sphere_terminal_carrier {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u : V) (t : ℕ) (ht : 4 ≤ t) (q : Fin 5 → V)
    (hlevel : ∀ i, G.edist u (q i) = (t : ℕ∞))
    (hfar : ∀ i j, i ≠ j → 6 ≤ G.edist (q i) (q j)) :
    ∃ x y : Fin 5 → V,
      (∀ i, G.edist u (x i) = (t - 1 : ℕ) ∧
        G.edist u (y i) = (t - 2 : ℕ) ∧ G.Adj (x i) (q i) ∧ G.Adj (y i) (x i)) ∧
      (G.induce (Set.range x ∪ Set.range y ∪
        {z | G.edist u z ≤ ((t - 3 : ℕ) : ℕ∞)})).Connected ∧
      (∀ i z, z ∈ Set.range x ∪ Set.range y ∪
        {z | G.edist u z ≤ ((t - 3 : ℕ) : ℕ∞)} →
        (G.Adj (x i) z ↔ z = y i)) ∧ G.IsIndepSet (Set.range x) := by
  classical
  choose x hxadj hxlevel using fun i => sphere_predecessor G u (q i) t (by omega) (hlevel i)
  choose y hyadj hylevel using fun i =>
    sphere_predecessor G u (x i) (t - 1) (by omega) (hxlevel i)
  have hylevel' : ∀ i, G.edist u (y i) = (t - 2 : ℕ) := by
    intro i
    simpa only [Nat.sub_sub, Nat.reduceAdd] using hylevel i
  let A : Set V := Set.range x ∪ Set.range y ∪
    {z | G.edist u z ≤ ((t - 3 : ℕ) : ℕ∞)}
  have hxA : ∀ i, x i ∈ A := fun i => Or.inl (Or.inl ⟨i, rfl⟩)
  have hyA : ∀ i, y i ∈ A := fun i => Or.inl (Or.inr ⟨i, rfl⟩)
  have hbA : {z | G.edist u z ≤ ((t - 3 : ℕ) : ℕ∞)} ⊆ A := fun _ hz => Or.inr hz
  have huA : u ∈ A := hbA (by simp)
  have hyr : ∀ i, (G.induce A).Reachable ⟨u, huA⟩ ⟨y i, hyA i⟩ := by
    intro i
    obtain ⟨w, hwy, hw⟩ := sphere_predecessor G u (y i) (t - 2) (by omega) (hylevel' i)
    have hwb : G.edist u w ≤ ((t - 3 : ℕ) : ℕ∞) := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using hw.le
    exact (sphere_ball_reachable G u (t - 3) A hbA w hwb).trans
      (show (G.induce A).Adj ⟨w, hbA hwb⟩ ⟨y i, hyA i⟩ from hwy).reachable
  have hr : ∀ z : A, (G.induce A).Reachable ⟨u, huA⟩ z := by
    rintro ⟨z, hz⟩
    rcases hz with (⟨i, rfl⟩ | ⟨i, rfl⟩) | hb
    · exact (hyr i).trans (show (G.induce A).Adj ⟨y i, hyA i⟩ ⟨x i, hxA i⟩ from hyadj i).reachable
    · exact hyr i
    · exact sphere_ball_reachable G u (t - 3) A hbA z hb
  have hconn : (G.induce A).Connected := by
    let : Nonempty A := ⟨⟨u, huA⟩⟩
    exact ⟨fun a b => (hr a).symm.trans (hr b)⟩
  have hxx : ∀ i j, ¬ G.Adj (x i) (x j) := by
    intro i j ha
    by_cases hij : i = j
    · subst j; exact ha.ne rfl
    have h1 := G.edist_triangle (u := q i) (v := x i) (w := q j)
    have h2 := G.edist_triangle (u := x i) (v := x j) (w := q j)
    rw [G.edist_eq_one_iff_adj.mpr (hxadj i).symm] at h1
    rw [G.edist_eq_one_iff_adj.mpr ha, G.edist_eq_one_iff_adj.mpr (hxadj j)] at h2
    have hh := (hfar i j hij).trans (h1.trans (add_le_add (le_refl 1) h2))
    norm_num at hh
  have hxy : ∀ i j, G.Adj (x i) (y j) → i = j := by
    intro i j ha
    by_contra hij
    have h1 := G.edist_triangle (u := q i) (v := x i) (w := q j)
    have h2 := G.edist_triangle (u := x i) (v := y j) (w := q j)
    have h3 := G.edist_triangle (u := y j) (v := x j) (w := q j)
    rw [G.edist_eq_one_iff_adj.mpr (hxadj i).symm] at h1
    rw [G.edist_eq_one_iff_adj.mpr ha] at h2
    rw [G.edist_eq_one_iff_adj.mpr (hyadj j), G.edist_eq_one_iff_adj.mpr (hxadj j)] at h3
    have hh := (hfar i j hij).trans (h1.trans (add_le_add (le_refl 1) (h2.trans (add_le_add (le_refl 1) h3))))
    norm_num at hh
  have hxb : ∀ i z, G.edist u z ≤ ((t - 3 : ℕ) : ℕ∞) → ¬ G.Adj (x i) z := by
    intro i z hz ha
    have hh := G.edist_triangle (u := u) (v := z) (w := x i)
    rw [hxlevel i, G.edist_eq_one_iff_adj.mpr ha.symm] at hh
    have hh' := hh.trans (add_le_add hz (le_refl 1))
    have hn : t - 1 ≤ (t - 3) + 1 := by exact_mod_cast hh'
    omega
  refine ⟨x, y, (fun i => ⟨hxlevel i, hylevel' i, hxadj i, hyadj i⟩), hconn, ?_, ?_⟩
  · intro i z hz
    constructor
    · intro ha
      rcases hz with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hb
      · exact (hxx i j ha).elim
      · exact congrArg y (hxy i j ha).symm
      · exact (hxb i z hb ha).elim
    · rintro rfl
      exact (hyadj i).symm
  · rw [isIndepSet_iff]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hxx i j

end TPerfect.Internal
end
