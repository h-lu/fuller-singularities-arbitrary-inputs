module

public import Fuller.Kernel

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
open scoped RealInnerProductSpace

variable {n k : ℕ} {H : E k →L[ℝ] E k} {e : E k}

def rawAxis (e : E k) (H : E k →L[ℝ] E k) : E k := (augment H e).inverse e

def unitAxis (e : E k) (H : E k →L[ℝ] E k) : E k := NormedSpace.normalize (rawAxis e H)

theorem rawAxis_smooth (hi : (augment H e).IsInvertible) : ContDiffAt ℝ ∞ (rawAxis e) H :=
  (hi.contDiffAt_map_inverse.comp H
    ((augment_smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt)).clm_apply contDiffAt_const

theorem rawAxis_eq (hi : (augment H e).IsInvertible) (he : ‖e‖ = 1) (hk : H e = 0) :
    rawAxis e H = e := by
  apply hi.injective
  rw [rawAxis,hi.self_apply_inverse,augment_apply,hk,zero_add,
    real_inner_self_eq_norm_sq,he,one_pow,one_smul]

theorem unitAxis_smooth (hi : (augment H e).IsInvertible) (hne : ⟪e,rawAxis e H⟫ ≠ 0) :
    ContDiffAt ℝ ∞ (unitAxis e) H := by
  have hn : rawAxis e H ≠ 0 := by rintro h; exact hne (by rw [h,inner_zero_right])
  have hd := rawAxis_smooth hi
  exact ((hd.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hd

/-- Skew symmetry implies the scalar pairing is either zero or one.
On the neighborhood of the simple kernel the zero alternative is excluded. -/
theorem unitAxis_spec (hH : Skew H) (hi : (augment H e).IsInvertible)
    (hne : ⟪e,rawAxis e H⟫ ≠ 0) :
    ‖unitAxis e H‖ = 1 ∧ H (unitAxis e H) = 0 ∧ nullity H = 1 := by
  let d := rawAxis e H
  have he : H d + ⟪e,d⟫ • e = e := hi.self_apply_inverse e
  have hz := congrArg (fun v => ⟪d,v⟫) he
  simp only [inner_add_right,real_inner_smul_right,hH.self,real_inner_comm e d,zero_add] at hz
  have h₁ : ⟪e,d⟫ = 1 := mul_right_cancel₀ hne (hz.trans (one_mul _).symm)
  rw [h₁,one_smul,add_eq_right] at he
  have dn : d ≠ 0 := by intro h; simp [h] at h₁
  have hu : ‖unitAxis e H‖ = 1 := NormedSpace.norm_normalize dn
  have hk : H (unitAxis e H) = 0 := by
    change H (‖d‖⁻¹ • d) = 0
    rw [map_smul,he,smul_zero]
  refine ⟨hu,hk,(kernel_line_iff hu hk).mpr ?_⟩
  intro v hv
  refine ⟨⟪e,v⟫ * ‖d‖,?_⟩
  change (⟪e,v⟫ * ‖d‖) • (‖d‖⁻¹ • d) = v
  rw [mul_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr dn)]
  apply hi.injective
  rw [map_smul,augment_apply,augment_apply,he,hv,h₁,one_smul,zero_add,zero_add]

theorem near_axis (hH : Skew H) (hd : nullity H = 1) (he : ‖e‖ = 1) (hk : H e = 0) :
    ∀ᶠ A in 𝓝 H, ContDiffAt ℝ ∞ (unitAxis e) A ∧
      (Skew A → ‖unitAxis e A‖ = 1 ∧ A (unitAxis e A) = 0 ∧ nullity A = 1) := by
  have hi := augment_invertible hH hd he hk
  have hne : ⟪e,rawAxis e H⟫ ≠ 0 := by
    rw [rawAxis_eq hi he hk,real_inner_self_eq_norm_sq,he,one_pow]
    exact one_ne_zero
  have ha : ContinuousAt (fun A => augment A e) H :=
    (augment_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hb : ContinuousAt (fun A => ⟪e,rawAxis e A⟫) H :=
    continuousAt_const.inner (rawAxis_smooth hi).continuousAt
  filter_upwards [ha.eventually hi.eventually_nhds,hb.eventually_ne hne] with A hA hne'
  exact ⟨unitAxis_smooth hA hne',fun hs => unitAxis_spec hs hA hne'⟩

theorem near_nullity_one (hH : Skew H) (hd : nullity H = 1) :
    ∀ᶠ A in 𝓝 H, Skew A → nullity A = 1 := by
  obtain ⟨e,he,hk⟩ := kernel_unit hd
  filter_upwards [near_axis hH hd he hk] with A ha hs
  exact (ha.2 hs).2.2

end Geometry
end Fuller
