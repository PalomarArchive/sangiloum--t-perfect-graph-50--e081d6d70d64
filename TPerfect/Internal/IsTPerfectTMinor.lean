module
public import TPerfect.TMinor
public import TPerfect.IsTPerfect
import TPerfect.Internal.InducedTPerfect
import TPerfect.Internal.IsTPerfectIso
import TPerfect.Internal.IsTPerfectTContraction
/-! Preservation along the literal finite operation sequence, the source manuscript. -/
public section
namespace TPerfect.Internal
universe u
/-- Every actual t-minor of a t-perfect finite graph is t-perfect. -/
theorem isTPerfect_t_minor
    {V W : Type u} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : IsTPerfect G)
    (hGH : is_t_minor G H) : IsTPerfect H := by
  classical
  have aux : ∀ {A B : Type u} [Finite A] [Finite B]
      (K : SimpleGraph A) (L : SimpleGraph B), is_t_minor K L →
      ∀ (fA : Fintype A) (fB : Fintype B), @IsTPerfect A fA K → @IsTPerfect B fB L := by
    intro A B _ _ K L h
    induction h with
    | refl K =>
      intro fA fB hK
      exact hK
    | @delete B _ _ K L h S ih =>
      intro fA fB hK
      letI : Fintype B := Fintype.ofFinite B
      exact isTPerfect_induce L S (ih fA inferInstance hK)
    | @contract B _ _ K L h a hs ih =>
      intro fA fB hK
      letI : Fintype B := Fintype.ofFinite B
      exact isTPerfect_tContraction L a hs (ih fA inferInstance hK)
    | @iso B C _ _ _ K L M h e ih =>
      intro fA fC hK
      letI : Fintype B := Fintype.ofFinite B
      letI : Fintype C := fC
      exact isTPerfect_iso e (ih fA inferInstance hK)
  exact aux G H hGH inferInstance inferInstance hG

end TPerfect.Internal
end
