module

public import Fuller.Regularity
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

open scoped Interval

variable {a b T : ℝ}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem ae_hasDerivAt_of_within {γ d : ℝ → X}
    (h : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivWithinAt γ (d x) (Icc a b) x) :
    ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt γ (d x) x := by
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  have hne (z : ℝ) : ∀ᵐ x : ℝ, x ≠ z := ae_iff.mpr (by simp)
  filter_upwards [h, hne a, hne b] with x hx hxa hxb hxab
  exact (hx hxab).hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne hxab.1 (Ne.symm hxa))
      (lt_of_le_of_ne hxab.2 hxb))

theorem intervalIntegrable_clm {w : ℝ → X} (L : X →L[ℝ] Y)
    (h : IntervalIntegrable w volume a b) : IntervalIntegrable (fun t => L (w t)) volume a b :=
  ⟨L.integrable_comp h.1,L.integrable_comp h.2⟩

variable [CompleteSpace X]

/-- A two-sided integral estimate for absolutely continuous vector-valued
curves. The comparison velocity only needs to be interval integrable. -/
theorem ac_integral_error {γ d w : ℝ → X} {C : ℝ}
    (hac : AbsolutelyContinuousOnInterval γ a b)
    (hw : IntervalIntegrable w volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt γ (d t) t)
    (hc : ∀ᵐ t ∂volume.restrict (uIcc a b), ‖d t - w t‖ ≤ C) :
    ‖γ b - γ a - ∫ t in a..b, w t‖ ≤ C * |b - a| := by
  obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℝ (γ b - γ a - ∫ t in a..b, w t)
  have hl := L.lipschitzWith.comp_absolutelyContinuousOnInterval hac
  have hf : ∀ᵐ t, t ∈ Ι a b → ‖deriv (L ∘ γ) t - L (w t)‖ ≤ C := by
    filter_upwards [(ae_restrict_iff' measurableSet_uIcc).mp (hd.and hc)] with t ht h
    obtain ⟨hd',hc'⟩ := ht (uIoc_subset_uIcc h)
    rw [(L.hasFDerivAt.comp_hasDerivAt t hd').deriv, ← L.map_sub]
    exact (L.le_of_opNorm_le hL _).trans (by simpa using hc')
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const_ae hf
  rw [intervalIntegral.integral_sub hl.intervalIntegrable_deriv (intervalIntegrable_clm L hw),
    hl.integral_deriv_eq_sub, L.intervalIntegral_comp_comm hw] at hi
  change L _ = ‖γ b - γ a - ∫ t in a..b, w t‖ at he
  rw [← he, map_sub, map_sub]
  exact (le_abs_self _).trans hi

theorem ac_dist_le {γ d : ℝ → X} {C : ℝ}
    (hac : AbsolutelyContinuousOnInterval γ a b)
    (hd : ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt γ (d t) t)
    (hc : ∀ᵐ t ∂volume.restrict (uIcc a b), ‖d t‖ ≤ C) :
    ‖γ b - γ a‖ ≤ C * |b - a| := by
  simpa using ac_integral_error (w := fun _ => 0) (C := C) hac intervalIntegrable_const hd
    (by simpa using hc)

variable {k : ℕ} {u : ℝ → E k}

def controlAverage (u : ℝ → E k) (a b : ℝ) : E k :=
  (b - a)⁻¹ • ∫ t in a..b, u t

theorem Admissible.intervalIntegrable (hu : Admissible T u) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) : IntervalIntegrable u volume a b := by
  have hT := ha.1.trans ha.2
  have hi : IntervalIntegrable u volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact Integrable.mono' (integrableOn_const (measure_Icc_lt_top (a := 0) (b := T)).ne)
      hu.1 hu.2
  exact hi.mono_set ((uIcc_of_le hT).symm ▸ uIcc_subset_Icc ha hb)

theorem Admissible.norm_controlAverage (hu : Admissible T u) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) : ‖controlAverage u a b‖ ≤ 1 := by
  have h : ∀ᵐ t, t ∈ Ι a b → ‖u t‖ ≤ 1 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with t ht h
    exact ht (uIcc_subset_Icc ha hb (uIoc_subset_uIcc h))
  rw [controlAverage, norm_smul, norm_inv, Real.norm_eq_abs]
  rcases eq_or_ne b a with rfl|hne
  · simp
  · have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const_ae h

/-- Average of the control appears with the signed time increment. -/
theorem integral_affine (h : IntervalIntegrable u volume a b) (z : X) (L : E k →L[ℝ] X) :
    (∫ t in a..b, z + L (u t)) = (b - a) • (z + L (controlAverage u a b)) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const (intervalIntegrable_clm L h),
    intervalIntegral.integral_const, L.intervalIntegral_comp_comm h, smul_add, controlAverage,
    map_smul]
  rcases eq_or_ne b a with rfl|hne
  · simp
  · rw [smul_inv_smul₀ (sub_ne_zero.mpr hne)]

end Fuller
