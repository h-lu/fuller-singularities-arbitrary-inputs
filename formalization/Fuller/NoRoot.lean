module

public import Fuller.Separation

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

theorem Arc.no_return {σ δ C : ℝ} {A : E k →L[ℝ] ℝ} (h : S.Arc γ u a b)
    (hne : b ≠ a) (hz : S.h (γ a) = 0) (ha : S.α e (γ a) = 0)
    (hs : ∀ x ∈ uIcc a b, S.Simple e (γ x)) (hσ : |σ| = 1) (hd : 0 < δ)
    (h₁ : ∀ x ∈ uIcc a b, ∀ v : E k, ‖v‖ ≤ 1 →
      δ - (σ * S.L (S.α e) (γ x) v + A (S.dh (γ x) v)) < 0)
    (h₂ : ∀ x ∈ uIcc a b, ∀ v : E k, ‖v‖ ≤ 1 → ‖S.L e (γ x) v‖ ≤ C)
    (h₃ : ∀ x ∈ uIcc a b, (C+‖A‖) * S.r (γ x) ≤ δ/4 * |b-a|) :
    S.h (γ b) ≠ 0 := by
  intro he
  let f := fun x => σ * S.s e (γ x)
  let g := fun x => σ * S.α e (γ x) + A (S.h (γ x))
  obtain ⟨hs₁,hs₂⟩ := h.comp (fun x hx => (hs x hx).ds)
  obtain ⟨ha₁,ha₂⟩ := h.comp (fun x hx => (hs x hx).dα)
  have hc := A.lipschitzWith.comp_absolutelyContinuousOnInterval h.h_ac
  refine ac_no_return (f := f) (g := g) hne hd (ac_scaled σ hs₁) ((ac_scaled σ ha₁).add hc)
    (by simp [f,s,hz]) (by simp [g,ha,hz]) ?_ ?_ (by simp [f,s,he])
  · filter_upwards [ae_restrict_mem measurableSet_uIcc,h.derivs,ha₂] with x hx hu hα
    have hd' := (hα.const_mul σ).add (A.hasFDerivAt.comp_hasDerivAt _ hu.2.2.1)
    exact (sub_neg.mp (h₁ x hx _ hu.2.1.1)).le.trans hd'.deriv.ge
  · filter_upwards [ae_restrict_mem measurableSet_uIcc,h.eqn,hs₂] with x hx hu hds
    have df : deriv f x = σ * S.L (S.s e) (γ x) (u x) := (hds.const_mul σ).deriv
    unfold g
    rw [df,(hs x hx).Ls,mul_add,add_sub_add_left_eq_sub]
    apply (abs_sub ..).trans
    rw [abs_mul,hσ,one_mul]
    apply le_trans _ (h₃ x hx)
    rw [add_mul]
    exact add_le_add ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (h₂ x hx _ hu.2.1) (norm_nonneg _))) (A.le_opNorm _)

/-- The strict exterior inequality forbids even a short return. Also
applies at ρ = 0. -/
theorem Arc.no_root (h : S.Arc γ u a b) (ht : t ∈ uIcc a b)
    (hz : S.h (γ t) = 0) (hs : ∀ᶠ z in 𝓝 (γ t), S.Simple e z)
    (hw : ‖S.w e (γ t)‖ ≤ 1) (ha : S.α e (γ t) = 0)
    (hb : S.ρ e (γ t) * |S.cRate e (γ t)| < |S.bRate e (γ t)|) :
    ∀ᶠ c in 𝓝[uIcc a b] t, S.h (γ c) = 0 → c = t := by
  have h' := hs.self_of_nhds
  obtain ⟨σ,δ,A,hσ,hδ,hg⟩ := h'.separation hw hb
  obtain ⟨C,hC,hL⟩ := h'.toReady.uniform_L h'.de
  have hp : 0 < C + ‖A‖ := by linarith [norm_nonneg A]
  have he := h.sublinear ht hz h' hw ha
    (div_pos (show 0 < δ/4 by positivity) hp)
  filter_upwards [self_mem_nhdsWithin,h.near ht hs,h.near ht (h'.acceleration_near hg),
    h.near ht hL,he] with c hc hc₁ hc₂ hc₃ hc₄ h₀
  by_contra hn
  refine (h.mono (uIcc_subset_uIcc ht hc)).no_return hn hz ha hc₁ hσ hδ hc₂ hc₃ ?_ h₀
  intro x hx
  have hi := mul_le_mul_of_nonneg_left (hc₄ h₀ x hx) hp.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at hi

end SwitchSystem
end Fuller
