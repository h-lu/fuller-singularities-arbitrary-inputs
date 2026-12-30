module

public import Fuller.Correction
public import Fuller.Acceleration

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

def supportRow (S : SwitchSystem X k) (e : X → E k) (z : X) : E k →L[ℝ] ℝ :=
  (innerSL ℝ (S.w e z)).comp (S.J e z)

theorem Simple.support_eq (h : S.Simple e z) (v : E k) :
    S.supportRow e z (S.dh z v) = ‖S.w e z‖^2 - ⟪S.w e z,v⟫ := by
  change ⟪S.w e z,S.J e z (S.dh z v)⟫ = _
  rw [SwitchSystem.dh,map_sub,h.JH,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_comm (e z),h.orth,mul_zero,sub_zero]
  unfold w
  rw [real_inner_self_eq_norm_sq]

theorem Simple.dist_sq (h : S.Simple e z) (hv : ‖v‖ ≤ 1) :
    ‖v - S.w e z‖ ^ 2 ≤ 2 * S.supportRow e z (S.dh z v) + (1 - ‖S.w e z‖ ^ 2) := by
  rw [h.support_eq,norm_sub_sq_real,real_inner_comm (S.w e z)]
  nlinarith [norm_nonneg v]

theorem Simple.nu_sq (h : S.Simple e z) (v : E k) : (ν e z v)^2 ≤ ‖v - S.w e z‖^2 := by
  have he := abs_real_inner_le_norm (e z) (v - S.w e z)
  rw [inner_sub_right,h.orth,sub_zero,h.unit,one_mul] at he
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) he _

theorem Simple.unit_dh {δ : ℝ} (h : S.Simple e z) (hu : ‖S.w e z‖ = 1)
    (ha : S.α e z = 0) (hd : 0 < δ) (hv : ‖v‖ ≤ 1) :
    |⟪v,S.dh z v⟫| < δ + (‖S.H z‖^2/δ) * S.supportRow e z (S.dh z v) := by
  have hw := h.dh_w
  rw [ha,zero_smul,SwitchSystem.dh,sub_eq_zero] at hw
  have he : S.dh z v = -(S.H z (v-S.w e z)) := by
    rw [SwitchSystem.dh,map_sub,neg_sub,hw]
  have h₁ : |⟪v,S.dh z v⟫| ≤ ‖S.H z‖ * ‖v-S.w e z‖ := by
    apply (abs_real_inner_le_norm ..).trans
    apply (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
    rw [one_mul,he,norm_neg]
    exact (S.H z).le_opNorm _
  have h₂ := h.dist_sq hv
  rw [hu,one_pow,sub_self,add_zero] at h₂
  refine h₁.trans_lt ?_
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [mul_add,← mul_assoc δ (_ / δ),mul_div_cancel₀ _ hd.ne']
  nlinarith only [sq_pos_of_pos hd,sq_nonneg (δ-‖S.H z‖*‖v-S.w e z‖),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖S.H z‖)]

omit [NormedSpace ℝ X] in
theorem near_strict {G : X → E k → ℝ}
    (hc : ∀ v, ContinuousAt (Function.uncurry G) (z,v))
    (h : ∀ v, ‖v‖ ≤ 1 → G z v < 0) :
    ∀ᶠ y in 𝓝 z, ∀ v, ‖v‖ ≤ 1 → G y v < 0 := by
  have he : ∀ᶠ y in 𝓝 z, ∀ v ∈ Metric.closedBall (0 : E k) 1, G y v < 0 := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    exact fun v hv => (hc v).eventually (gt_mem_nhds (h v (by simpa using hv)))
  exact he.mono fun _ hh v hv => hh _ (by simpa using hv)

theorem Ready.dh_cont (h : S.Ready z) (v : E k) :
    ContinuousAt (Function.uncurry S.dh) (z,v) :=
  (h.da.continuousAt.comp continuousAt_fst).sub
    ((h.dH.continuousAt.comp continuousAt_fst).clm_apply continuousAt_snd)

theorem Ready.Llinear (h : S.Ready z) (A : E k →L[ℝ] ℝ) (v : E k) :
    S.L (A ∘ S.h) z v = A (S.dh z v) := by
  rw [L,fderiv_comp z A.differentiableAt (h.dh.differentiableAt (by simp)),
    A.fderiv,ContinuousLinearMap.comp_apply,h.rate]

end SwitchSystem
end Fuller
