module

public import Fuller.Gap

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

def invControl (S : SwitchSystem X k) (z : X) : E k := (S.H z).inverse (S.a z)

theorem Ready.inv_smooth (hr : S.Ready z) (hi : (S.H z).IsInvertible) :
    ContDiffAt ℝ ∞ S.invControl z :=
  (hi.contDiffAt_map_inverse.comp z hr.dH).clm_apply hr.da

theorem inv_dh (hi : (S.H z).IsInvertible) : S.dh z (S.invControl z) = 0 := by
  rw [dh,invControl,hi.self_apply_inverse,sub_self]

theorem Arc.inv_zero {C δ : ℝ} (h : S.Arc γ u a b) (ha : S.h (γ a) = 0)
    (hC : 1 ≤ C) (hd : 0 < δ) (hl : 2 * (C / δ) * |b-a| ≤ 1)
    (hi : ∀ x ∈ uIcc a b, (S.H (γ x)).IsInvertible ∧ ‖S.invControl (γ x)‖ ≤ 1 - δ ∧
      ∀ v : E k, ‖v‖ ≤ 1 → ‖S.L S.invControl (γ x) v‖ ≤ C) :
    ∀ x ∈ uIcc a b, S.h (γ x) = 0 := by
  have hc : 0 ≤ C := by linarith
  obtain ⟨hac,hder⟩ := h.gap_deriv
    (fun x hx => (h.ready x hx).inv_smooth (hi x hx).1)
  have hest : ∀ᵐ x ∂volume.restrict (uIcc a b), |deriv (S.gap S.invControl ∘ γ) x| ≤
      C / δ * (|(S.gap S.invControl ∘ γ) x| + 0) := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc,hder,h.eqn] with x hx hy he
    obtain ⟨hi',hw,hL⟩ := hi x hx
    rw [hy,(h.ready x hx).dgap,inv_dh hi',inner_zero_right,zero_sub,abs_neg,add_zero]
    calc
      _ ≤ ‖S.L S.invControl (γ x) (u x)‖ * ‖S.h (γ x)‖ := abs_real_inner_le_norm ..
      _ ≤ C * ‖S.h (γ x)‖ := mul_le_mul_of_nonneg_right (hL _ he.2.1) (norm_nonneg _)
      _ = C / δ * (δ * S.r (γ x)) := by rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_gap hw).trans (le_abs_self _)) (by positivity)
  have hb := ac_small hac (gap_zero _ ha) le_rfl (by positivity) hl hest
  intro x hx
  have h₁ := (le_gap (hi x hx).2.1).trans ((le_abs_self _).trans (hb x hx))
  rw [mul_zero] at h₁
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h₁ hd)

variable [CompleteSpace X]

theorem Arc.inv_smooth_on_zero (h : S.Arc γ u a b)
    (hz : ∀ x ∈ uIcc a b, S.h (γ x) = 0)
    (hi : ∀ x ∈ uIcc a b, (S.H (γ x)).IsInvertible ∧ ‖S.invControl (γ x)‖ ≤ 1)
    {T : ℝ} (ht : uIcc a b ∈ 𝓝 t) : SmoothNear T u t := by
  apply h.smooth (w := S.invControl)
    (fun x hx => ⟨(h.ready x hx).inv_smooth (hi x hx).1,(hi x hx).2⟩) _ ht
  filter_upwards [ae_restrict_mem measurableSet_uIcc,h.zero_rate hz] with x hx hd
  apply (hi x hx).1.injective
  rw [Function.comp_apply,invControl,(hi x hx).1.self_apply_inverse]
  exact (sub_eq_zero.mp hd).symm

/-- Near an interior compatible control with invertible H, both directions
from a switching zero give a smooth representative in the segment interior. -/
theorem Arc.inv_regular (h : S.Arc γ u a b) (ht : t ∈ uIcc a b) (hz : S.h (γ t) = 0)
    (hi : (S.H (γ t)).IsInvertible) (hw : ‖S.invControl (γ t)‖ < 1) (T : ℝ) :
    ∀ᶠ c in 𝓝[uIcc a b] t, ∀ x, uIcc t c ∈ 𝓝 x → SmoothNear T u x := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr hw)
  have hr := h.ready t ht
  have hv := hr.inv_smooth hi
  obtain ⟨C,hC,hL⟩ := hr.uniform_L hv
  have he := (hr.dH.continuousAt.eventually hi.eventually_nhds).and
    ((hv.continuousAt.norm.eventually (gt_mem_nhds (show ‖S.invControl (γ t)‖ < 1 - δ
      by linarith))).and hL)
  filter_upwards [h.near ht he,self_mem_nhdsWithin,eventually_short (2*(C/δ)) one_pos]
    with c hc hc' hl x hx
  have h' := h.mono (uIcc_subset_uIcc ht hc')
  have hh := h'.inv_zero hz hC hδ hl.le fun y hy =>
    ⟨(hc y hy).1,(hc y hy).2.1.le,(hc y hy).2.2⟩
  exact h'.inv_smooth_on_zero hh (fun y hy =>
    ⟨(hc y hy).1,(hc y hy).2.1.le.trans (sub_le_self _ hδ.le)⟩) hx

end SwitchSystem
end Fuller
