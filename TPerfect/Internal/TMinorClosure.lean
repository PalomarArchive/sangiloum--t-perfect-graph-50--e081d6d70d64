module
public import TPerfect.IsTPerfect
public import TPerfect.OddWheel
public import TPerfect.TMinor
import TPerfect.Internal.IsTPerfectTMinor
import TPerfect.Internal.OddWheelObstruction
/-! Joint source lemma. -/
public section
namespace TPerfect.Internal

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
by
  refine ⟨?_, ?_, ?_⟩
  · intro V W _ _ G H hG hGH
    exact isTPerfect_t_minor G H hG hGH
  · intro V _ G hw
    exact odd_wheel_not_tPerfect G hw
  · intro V _ G hG hminor
    obtain ⟨W, instW, H, hGH, hw⟩ := hminor
    letI := instW
    exact odd_wheel_not_tPerfect H hw (isTPerfect_t_minor G H hG hGH)

end TPerfect.Internal
end
