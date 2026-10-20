module
public import TPerfect.ExtensionSetting

@[expose] public section
namespace TPerfect

noncomputable def internalDepth {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : Set V) (q : V)
    (_hconn : (G.induce (C ∪ {q})).Connected)
    (v : ↥(C ∪ {q})) : ℕ :=
  (G.induce (C ∪ {q})).dist ⟨q, Or.inr (Set.mem_singleton q)⟩ v

end TPerfect
end
