module
public import TPerfect.RopeSetting
public import TPerfect.Covering
public import TPerfect.ClosedBall

@[expose] public section
namespace TPerfect

/-- A positive-segment partial rope, with the zero-segment start handled separately. -/
def is_positive_partial_rope_v2 {V : Type*} [Fintype V]
    (G : SimpleGraph V) (X : Set V) (o : X) (s : ℕ)
    (Cstar Bstar : Set V) (q1 : V)
    (ρ : {n : ℕ // 1 ≤ n ∧ n ≤ 4})
    (q : Fin (ρ.val + 1) → V)
    (Q : (i : Fin ρ.val) → Fin 2 → G.Walk (q i.castSucc) (q i.succ))
    (B C : Set V) : Prop :=
  let last := q (Fin.last ρ.val)
  let old : Set V := {x | ∃ (i : Fin ρ.val) (h : Fin 2), x ∈ (Q i h).support}
  is_rope_setting G X o s Cstar Bstar q1 ∧
  q 0 = q1 ∧ B ⊆ Bstar ∧ C ⊆ Cstar ∧
  (∀ i : Fin ρ.val, q i.succ ∈ Cstar \ C) ∧
  (∀ (i : Fin ρ.val) (h : Fin 2),
    (Q i h).IsPath ∧ (Q i h).toSubgraph.IsInduced) ∧
  (∀ i : Fin ρ.val, Odd (Q i 0).length ∧
    (Even (Q i 1).length ∨ Q i 1 = Q i 0)) ∧
  (∀ choice : Fin ρ.val → Fin 2,
    ∃ P : G.Walk q1 (q (Fin.last ρ.val)),
      P.IsPath ∧ P.toSubgraph.IsInduced ∧
      P.toSubgraph = ⨆ i : Fin ρ.val, (Q i (choice i)).toSubgraph) ∧
  (covers G B C ∧ (G.induce (C ∪ {last})).Connected) ∧
  ((∀ c ∈ C, ∀ x ∈ old \ {last}, ¬ G.Adj c x) ∧
    ∀ i : Fin ρ.val, ∀ x ∈ C ∪ {last}, (6 : ℕ∞) ≤ G.edist (q i.castSucc) x) ∧
  (∀ i j : Fin (ρ.val + 1), i < j → (6 : ℕ∞) ≤ G.edist (q i) (q j)) ∧
  (∀ (i : Fin ρ.val) (h : Fin 2), ∀ b ∈ B,
    ∀ x ∈ ({v | v ∈ (Q i h).support} \ closedBall G (q i.succ) 3),
      ¬ G.Adj b x) ∧
  (∀ (i : Fin ρ.val) (h : Fin 2),
    {v | v ∈ (Q i h).support} ⊆ Cstar ∪ {q1} ∪ (Bstar ∩ closedBall G (q i.succ) 2)) ∧
  ((∀ x ∈ old \ {last}, x ∉ B ∪ C) ∧ last ∉ B)

end TPerfect
end
