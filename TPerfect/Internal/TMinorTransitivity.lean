module
public import TPerfect.TMinor
public section
namespace TPerfect.Internal
/-- Concatenate two finite sequences of the source minor operations. -/
theorem t_minor_trans {V W Z : Type u} [Finite V] [Finite W] [Finite Z]
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Z}
    (hGH : is_t_minor G H) (hHK : is_t_minor H K) : is_t_minor G K := by
  induction hHK with
  | refl => exact hGH
  | delete h S ih => exact is_t_minor.delete (ih hGH) S
  | contract h v hs ih => exact is_t_minor.contract (ih hGH) v hs
  | iso h e ih => exact is_t_minor.iso (ih hGH) e
end TPerfect.Internal
end
