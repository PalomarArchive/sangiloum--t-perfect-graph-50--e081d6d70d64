module
public import TPerfect.OddWheel
public import TPerfect.TMinor
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TPerfect.Internal.OddCycleMarkedArcsCompression
import TPerfect.Internal.InducedCycleIndexing
import TPerfect.Internal.TMinorTransitivity
import Mathlib.Tactic

/-! An induced cycle with three odd marked arcs and an outside three-spoke hub
has an actual odd-wheel t-minor. -/
public section
namespace TPerfect.Internal
open SimpleGraph

private theorem odd_cycle_single_hub_minor_aux (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (a b c hub : V)
      (A : G.Walk a b) (B : G.Walk b c) (D : G.Walk c a),
      (A.append (B.append D)).IsCycle →
      (A.append (B.append D)).toSubgraph.IsInduced →
      Odd A.length → Odd B.length → Odd D.length →
      hub ∉ (A.append (B.append D)).support →
      (∀ x : V, x = hub ∨ x ∈ (A.append (B.append D)).support) →
      G.Adj hub a → G.Adj hub b → G.Adj hub c → Fintype.card V ≤ n →
      ∃ (W : Type u) (instW : Fintype W), letI := instW
        ∃ H : SimpleGraph W, is_t_minor G H ∧ is_odd_wheel H := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V instV G a b c hub A B D hcycle hind hA hB hD hout hwhole ha hb hc hn
    by_cases huniv : ∀ x ∈ (A.append (B.append D)).support, G.Adj hub x
    · have hodd : Odd (A.append (B.append D)).length := by
        simpa only [Walk.length_append] using hA.add_even (hB.add_odd hD)
      exact ⟨V, instV, G, is_t_minor.refl G,
        odd_wheel_of_universal_hub G (A.append (B.append D))
          hcycle hind hodd hub hout hwhole huniv⟩
    · push_neg at huniv
      obtain ⟨u, hu, hnu⟩ := huniv
      obtain ⟨hs, A', B', D', hA', hB', hD', hcycle', hind', hout', hwhole', hcard,
        ha', hb', hc'⟩ := odd_cycle_marked_arcs_compression G a b c hub A B D
          hcycle hind hA hB hD hout hwhole ha hb hc u hu hnu
      letI : Fintype (Quotient (closedStarSetoid G u)) := Fintype.ofFinite _
      have hlt : Fintype.card (Quotient (closedStarSetoid G u)) < n := hcard.trans_le hn
      obtain ⟨W, instW, H, hm, hw⟩ :=
        ih (Fintype.card (Quotient (closedStarSetoid G u))) hlt
          (tContraction G u hs) (Quotient.mk _ a) (Quotient.mk _ b)
          (Quotient.mk _ c) (Quotient.mk _ hub) A' B' D'
          hcycle' hind' hA' hB' hD' hout' hwhole' ha' hb' hc' le_rfl
      letI : Fintype W := instW
      exact ⟨W, instW, H,
        t_minor_trans (is_t_minor.contract (is_t_minor.refl G) u hs) hm, hw⟩

/-- A whole induced cycle cut into three odd arcs, together with an outside hub
adjacent to their three endpoints, contains a literal odd wheel as a t-minor. -/
theorem odd_cycle_single_hub_minor {V : Type u} [Fintype V]
    (G : SimpleGraph V) (a b c hub : V)
    (A : G.Walk a b) (B : G.Walk b c) (D : G.Walk c a)
    (hcycle : (A.append (B.append D)).IsCycle)
    (hind : (A.append (B.append D)).toSubgraph.IsInduced)
    (hA : Odd A.length) (hB : Odd B.length) (hD : Odd D.length)
    (houtside : hub ∉ (A.append (B.append D)).support)
    (hwhole : ∀ x : V, x = hub ∨ x ∈ (A.append (B.append D)).support)
    (ha : G.Adj hub a) (hb : G.Adj hub b) (hc : G.Adj hub c) :
    ∃ (W : Type u) (instW : Fintype W), letI := instW
      ∃ H : SimpleGraph W, is_t_minor G H ∧ is_odd_wheel H := by
  exact odd_cycle_single_hub_minor_aux (Fintype.card V) G a b c hub A B D
    hcycle hind hA hB hD houtside hwhole ha hb hc le_rfl

end TPerfect.Internal
end
