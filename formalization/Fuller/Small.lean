module

public import Fuller.Rate

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace SwitchSystem
open scoped Interval
variable {a b t D C τ : ℝ} {f : ℝ → ℝ}

/-- One-sided derivative comparison in either traversal direction. -/
def Forward (τ a b : ℝ) : Prop := (τ = 1 ∧ a ≤ b) ∨ (τ = -1 ∧ b ≤ a)

theorem forward_exists (a b : ℝ) : ∃ τ, Forward τ a b := by
  rcases le_total a b with h|h
  · exact ⟨1,Or.inl ⟨rfl,h⟩⟩
  · exact ⟨-1,Or.inr ⟨rfl,h⟩⟩

theorem Forward.unit (h : Forward τ a b) : |τ| = 1 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp

theorem Forward.mul (h : Forward τ a b) : τ * (b-a) = |b-a| := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [neg_one_mul,abs_of_nonpos (sub_nonpos.mpr h)]

theorem Forward.split (h : Forward τ a b) (ht : t ∈ uIcc a b) :
    Forward τ a t ∧ Forward τ t b := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [uIcc_of_le h] at ht
    exact ⟨Or.inl ⟨rfl,ht.1⟩,Or.inl ⟨rfl,ht.2⟩⟩
  · rw [uIcc_of_ge h] at ht
    exact ⟨Or.inr ⟨rfl,ht.2⟩,Or.inr ⟨rfl,ht.1⟩⟩

theorem ac_directed (h : Forward τ a b) (hac : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), τ * deriv f x ≤ C) :
    f b - f a ≤ C * |b-a| := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · simp only [uIcc_of_le h,one_mul] at hd
    have hi := intervalIntegral.integral_mono_ae_restrict h hac.intervalIntegrable_deriv
      (intervalIntegrable_const (c := C)) hd
    rwa [hac.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,
      mul_comm,← abs_of_nonneg (sub_nonneg.mpr h)] at hi
  · simp only [uIcc_of_ge h,neg_one_mul] at hd
    have hi := intervalIntegral.integral_mono_ae_restrict h hac.symm.intervalIntegrable_deriv.neg
      (intervalIntegrable_const (c := C)) hd
    simp only [Pi.neg_apply] at hi
    rw [intervalIntegral.integral_neg,hac.symm.integral_deriv_eq_sub,
      intervalIntegral.integral_const,smul_eq_mul,neg_sub,mul_comm] at hi
    rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]

theorem ac_abs_le (hac : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), |deriv f x| ≤ C) :
    |f b - f a| ≤ C * |b-a| := by
  exact ac_dist_le (d := deriv f) hac
    (((ae_restrict_iff' measurableSet_uIcc).mpr hac.ae_differentiableAt).mono
      fun _ h => h.hasDerivAt) hd

theorem abs_max (hac : AbsolutelyContinuousOnInterval f a b) :
    ∃ x ∈ uIcc a b, ∀ y ∈ uIcc a b, |f y| ≤ |f x| :=
  isCompact_uIcc.exists_isMaxOn nonempty_uIcc hac.continuousOn.abs

/-- Short interval estimate with constant forcing. Taking D = 0 gives
two-sided uniqueness from a zero. -/
theorem ac_small (hac : AbsolutelyContinuousOnInterval f a b)
    (hz : f a = 0) (hD : 0 ≤ D) (hC : 0 ≤ C) (hl : 2 * C * |b-a| ≤ 1)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), |deriv f x| ≤ C * (|f x| + D)) :
    ∀ x ∈ uIcc a b, |f x| ≤ 2 * C * |b-a| * D := by
  obtain ⟨t,ht,hmax⟩ := abs_max hac
  have hs := uIcc_subset_uIcc left_mem_uIcc ht
  have he : |f t - f a| ≤ C * (|f t| + D) * |t-a| := by
    apply ac_abs_le (hac.mono hs)
    filter_upwards [ae_restrict_mem measurableSet_uIcc,
      ae_restrict_of_ae_restrict_of_subset hs hd] with y hy hdy
    exact hdy.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hmax _ (hs hy)) _) hC)
  rw [hz,sub_zero] at he
  have hu : |f t| ≤ C * (|f t| + D) * |b-a| := by
    exact he.trans (mul_le_mul_of_nonneg_left (subinterval_length left_mem_uIcc ht) (by positivity))
  intro x hx
  apply (hmax x hx).trans
  linarith only [hu, mul_le_mul_of_nonneg_right hl (abs_nonneg (f t))]

theorem eventually_short (C : ℝ) {a : ℝ} {s : Set ℝ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[s] a, C * |b-a| < δ := by
  have hc : Continuous (fun b => C * |b - a|) := by fun_prop
  exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hδ))

end SwitchSystem
end Fuller
