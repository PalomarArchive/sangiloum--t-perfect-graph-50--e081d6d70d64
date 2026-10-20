module
public import TPerfect.Covering
public import TPerfect.OddGirthAtLeast

@[expose] public section
namespace TPerfect

/-- The source's extension setting. -/
def is_extension_setting {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B C : Set V) (q : V) : Prop :=
  OddGirthAtLeast G 15 ∧ q ∉ C ∧ covers G B C ∧
    (G.induce (C ∪ {q})).Connected

end TPerfect
end
