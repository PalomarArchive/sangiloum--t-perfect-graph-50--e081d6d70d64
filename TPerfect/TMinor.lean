module
public import TPerfect.TContraction
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Quotient

@[expose] public section
namespace TPerfect

/-- Finite vertex deletions, stable-neighborhood contractions and relabeling. -/
inductive is_t_minor : {V : Type u} → [Finite V] → SimpleGraph V →
    {W : Type u} → [Finite W] → SimpleGraph W → Prop
  | refl {V : Type u} [Finite V] (G : SimpleGraph V) : is_t_minor G G
  | delete {V W : Type u} [Finite V] [Finite W]
      {G : SimpleGraph V} {H : SimpleGraph W} (h : is_t_minor G H) (S : Set W) :
      is_t_minor G (H.induce S)
  | contract {V W : Type u} [Finite V] [Finite W]
      {G : SimpleGraph V} {H : SimpleGraph W} (h : is_t_minor G H)
      (v : W) (hs : H.IsIndepSet (H.neighborSet v)) :
      is_t_minor G (tContraction H v hs)
  | iso {V W Z : Type u} [Finite V] [Finite W] [Finite Z]
      {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Z}
      (h : is_t_minor G H) (e : H ≃g K) : is_t_minor G K

end TPerfect
end
