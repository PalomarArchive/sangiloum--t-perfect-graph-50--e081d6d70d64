module
public import TPerfect.ExtensionSetting
public import TPerfect.ClosedBall

@[expose] public section
namespace TPerfect

/-- An extension, with its one or two induced paths and all six separation conditions. -/
def is_extension {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B C : Set V) (q : V) (B' C' : Set V) (q' : V)
    (paths : Finset (G.Walk q q')) : Prop :=
  is_extension_setting G B C q ∧
  B' ⊆ B ∧ C' ⊆ C ∧ q' ∈ C \ C' ∧
  (paths.card = 1 ∨ paths.card = 2) ∧
  (G.induce (C' ∪ {q'})).Connected ∧ covers G B' C' ∧
  (∀ v ∈ C' ∪ {q'}, (6 : ℕ∞) ≤ G.edist q v) ∧
  q ∉ B' ∧
  ∀ Q ∈ paths,
    Q.IsPath ∧ Q.toSubgraph.IsInduced ∧
    (∀ v ∈ Q.support, v ∈ (C \ C') ∪ (B \ B') ∪ {q}) ∧
    (∀ b ∈ B', ∀ v ∈ Q.support, v ∉ closedBall G q' 3 → ¬ G.Adj b v) ∧
    (∀ v ∈ Q.support, v ∈ C ∪ {q} ∪ ((B ∩ closedBall G q' 2) \ closedBall G q 4)) ∧
    (∀ c ∈ C', ∀ v ∈ Q.support, v ≠ q' → ¬ G.Adj c v)

end TPerfect
end
