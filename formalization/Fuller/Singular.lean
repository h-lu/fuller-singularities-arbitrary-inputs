module

public import Fuller.Interior

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace SwitchSystem
open Geometry
open scoped RealInnerProductSpace Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
  {S : SwitchSystem X k} {u : ℝ → E k} {γ : ℝ → X} {z : X} {v : E k}
  {a b t : ℝ}

variable {e : X → E k}

theorem Interior.unique (h : S.Interior e z) (hd : S.dh z v = 0)
    (hv : S.L (S.α e) z v = 0) : v = S.singular e z := by
  have he := h.eliminate v
  rw [hd,map_zero,add_zero] at he
  rw [he,h.alpha_along] at hv
  have hl : ν e z v = S.root e z := by
    apply mul_right_cancel₀ h.cn
    linarith only [hv,h.root_eq]
  rw [he,hl]
  rfl

theorem Arc.smooth_on_singular [CompleteSpace X] (h : S.Arc γ u a b)
    (hi : ∀ x ∈ uIcc a b, S.Interior e (γ x)) (hz : ∀ x ∈ uIcc a b, S.h (γ x) = 0)
    {T : ℝ} (ht : uIcc a b ∈ 𝓝 t) : SmoothNear T u t := by
  apply h.smooth (w := S.singular e)
    (fun x hx => ⟨(hi x hx).dsingular,(hi x hx).singular_lt.le⟩) _ ht
  filter_upwards [ae_restrict_mem measurableSet_uIcc,h.zero_rate hz,
    (h.comp (fun x hx => (hi x hx).dα)).2,
    ae_restrict_of_ae (ae_level (S.α e ∘ γ) 0)] with x hx hd ha hl
  apply (hi x hx).unique hd
  have he : S.α e (γ x) = 0 := by
    rw [← (hi x hx).project (u x),hd,inner_zero_right]
  exact hl he _ ha

end SwitchSystem
end Fuller
