module
public import TPerfect.IsTPerfect
public import TPerfect.OddWheel
public import TPerfect.TMinor
import TPerfect.Internal.TMinorClosure

/-! Minor preservation and odd-wheel obstruction, the source manuscript. -/

public section
namespace TPerfect

/-- T-minors preserve t-perfection; odd wheels are excluded, including as t-minors. -/
theorem t_minor_and_odd_wheel :
    (∀ {V W : Type u} [Fintype V] [Fintype W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      IsTPerfect G → is_t_minor G H → IsTPerfect H) ∧
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      is_odd_wheel G → ¬ IsTPerfect G) ∧
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      IsTPerfect G → ¬ ∃ (W : Type u) (instW : Fintype W),
        letI := instW
        ∃ H : SimpleGraph W, is_t_minor G H ∧ is_odd_wheel H) :=
by exact TPerfect.Internal.t_minor_and_odd_wheel

end TPerfect
end
