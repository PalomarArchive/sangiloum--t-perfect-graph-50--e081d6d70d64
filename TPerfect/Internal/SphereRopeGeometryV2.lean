module
public import TPerfect.QuasiFiveArithmeticRopeV2
public import TPerfect.OddGirthAtLeast
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import TPerfect.Internal.SphereThreeAttachments
import TPerfect.Internal.RopeThreeOddArcsV2

/-! Actual three-arc cycle and connected bipartite attachments from sphere rope data. -/
public section
namespace TPerfect.Internal
open SimpleGraph

theorem sphere_rope_geometry_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ho : OddGirthAtLeast G 7)
    (u : V) (t : ℕ) (ht : 4 ≤ t)
    (hrope : ∃ (q : Fin 5 → V)
      (Q : (i : Fin 5) → Fin 2 → G.Walk (q i) (q (i + 1))),
      is_quasi_five_arithmetic_rope_v2 G {x : V | G.edist u x = (t : ℕ∞)} q Q) :
    ∃ (a b c : V) (A : G.Walk a b) (B : G.Walk b c) (D : G.Walk c a),
      Odd A.length ∧ Odd B.length ∧ Odd D.length ∧
      (A.append (B.append D)).IsCycle ∧
      (A.append (B.append D)).toSubgraph.IsInduced ∧
      ∃ T : Set V, (∀ x ∈ T, x ∉ (A.append (B.append D)).support) ∧
        (G.induce T).Connected ∧ ∃ col : (G.induce T).Coloring (Fin 2),
          (∀ z : T, col z = 0 → ∀ w ∈ (A.append (B.append D)).support,
            ¬ G.Adj z.val w) ∧
          (∃ z : T, col z = 1 ∧ G.Adj z.val a) ∧
          (∃ z : T, col z = 1 ∧ G.Adj z.val b) ∧
          (∃ z : T, col z = 1 ∧ G.Adj z.val c) := by
  obtain ⟨q, Q, hr⟩ := hrope
  have hlevel : ∀ i, G.edist u (q i) = (t : ℕ∞) := by
    intro i
    exact hr.2.1 i 0 _ (Q i 0).start_mem_support
  obtain ⟨i,j,k,hij,hjk,T,hbelow,hconn,col,hanti,hi,hj,hk⟩ :=
    sphere_three_attachments G ho u t ht q hlevel hr.2.2.2.2.2
  obtain ⟨A,B,D,ha,hb,hd,hcy,hind,hlevelC⟩ :=
    rope_three_odd_arcs_v2 G _ q Q hr i j k hij hjk
  refine ⟨q i,q j,q k,A,B,D,ha,hb,hd,hcy,hind,T,?_,hconn,col,?_,hi,hj,hk⟩
  · intro x hx hc
    have hh := hbelow x hx
    rw [hlevelC x hc] at hh
    exact (lt_irrefl _ hh)
  · intro z hz w hw
    exact hanti z hz w (hlevelC w hw)

end TPerfect.Internal
end
