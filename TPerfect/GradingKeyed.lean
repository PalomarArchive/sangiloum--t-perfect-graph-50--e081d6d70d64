module
public import TPerfect.GradingPlain

@[expose] public section
namespace TPerfect

/-- Keyed means not plain. -/
def is_keyed {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V)
    (hs : is_extension_setting G B C q)
    (z : {z : V // z ∈ C ∧ 5 < G.edist q z}) : Prop :=
  ¬ is_plain G B C q hs z

end TPerfect
end
