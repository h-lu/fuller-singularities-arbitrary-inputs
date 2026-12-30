module

public import Fuller.Small

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace SwitchSystem
open scoped Interval

variable {f g : ℝ → ℝ} {a b δ τ : ℝ}

theorem ac_lower (hd : Forward τ a b) (h : AbsolutelyContinuousOnInterval g a b)
    (hg : ∀ᵐ x ∂volume.restrict (uIcc a b), δ ≤ deriv g x) :
    δ * |b-a| ≤ τ * (g b - g a) := by
  rcases hd with ⟨rfl,h₁⟩|⟨rfl,h₁⟩
  · rw [uIcc_of_le h₁] at hg
    have hi := intervalIntegral.integral_mono_ae_restrict h₁ (intervalIntegrable_const (c := δ))
      h.intervalIntegrable_deriv hg
    rw [one_mul,abs_of_nonneg (sub_nonneg.mpr h₁)]
    rwa [h.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  · rw [uIcc_of_ge h₁] at hg
    have hi := intervalIntegral.integral_mono_ae_restrict h₁ (intervalIntegrable_const (c := δ))
      h.symm.intervalIntegrable_deriv hg
    rw [neg_one_mul,neg_sub,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₁)]
    rwa [h.symm.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi

theorem ae_diff (h : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume.restrict (uIcc a b), DifferentiableAt ℝ f x :=
  (ae_restrict_iff' measurableSet_uIcc).mpr h.ae_differentiableAt

theorem ac_scaled (c : ℝ) (h : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => c * f x) a b :=
  (ContinuousLinearMap.lsmul ℝ ℝ c).lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem ac_no_return (hab : b ≠ a) (hp : 0 < δ)
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b)
    (hz : f a = 0) (hz' : g a = 0)
    (h₁ : ∀ᵐ x ∂volume.restrict (uIcc a b), δ ≤ deriv g x)
    (h₂ : ∀ᵐ x ∂volume.restrict (uIcc a b), |deriv f x - g x| ≤ δ/4 * |b-a|) :
    f b ≠ 0 := by
  intro he
  obtain ⟨τ,hτ⟩ := forward_exists a b
  let P := fun x : ℝ => δ/2 * (x-a)^2
  have hP : ContDiff ℝ 1 P := by unfold P; fun_prop
  have hd (x : ℝ) : HasDerivAt P (δ*(x-a)) x := by
    convert (((hasDerivAt_id' x).sub_const a).pow 2).const_mul (δ/2) using 1
    norm_num
    ring
  have hh : (P b - f b) - (P a - f a) ≤ δ / 4 * |b-a| * |b-a| := by
    apply ac_directed hτ (hP.contDiffOn.absolutelyContinuousOnInterval.sub hf)
    filter_upwards [ae_restrict_mem measurableSet_uIcc,ae_diff hf,h₂] with x hx hdx h₂x
    have ht := (hτ.split hx).1
    have hl := ac_lower ht (hg.mono (uIcc_subset_uIcc left_mem_uIcc hx))
      (ae_restrict_of_ae_restrict_of_subset (uIcc_subset_uIcc left_mem_uIcc hx) h₁)
    rw [hz',sub_zero,← ht.mul] at hl
    rw [((hd x).sub hdx.hasDerivAt).deriv]
    have hle := le_abs_self (τ * (g x - deriv f x))
    rw [abs_mul,hτ.unit,one_mul,abs_sub_comm] at hle
    linarith only [hl,hle,h₂x]
  simp only [P,hz,he,sub_zero,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero] at hh
  rw [mul_assoc,← sq,sq_abs] at hh
  nlinarith [mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hab))]

theorem ac_upper_shift (h : Forward τ a b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), |deriv f x| ≤ δ + deriv g x) :
    f b - f a - τ * (g b - g a) ≤ δ * |b-a| := by
  have h' : (f b - τ * g b) - (f a - τ * g a) ≤ δ * |b-a| := by
    apply ac_directed h (hf.sub (ac_scaled τ hg))
    filter_upwards [ae_diff hf,ae_diff hg,hd] with x hx hy he
    rw [(hx.hasDerivAt.sub (hy.hasDerivAt.const_mul τ)).deriv]
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> linarith [abs_le.mp he]
  linarith only [h']

/-- Integrated bound using a supporting functional vanishing at both ends.
The two signed estimates cancel its value at each intermediate time. -/
theorem ac_between (hp : 0 ≤ δ) (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (ha : f a = 0) (hb : f b = 0) (ha' : g a = 0) (hb' : g b = 0)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc a b), |deriv f x| ≤ δ + deriv g x) :
    ∀ x ∈ uIcc a b, f x ≤ δ * |b-a| := by
  intro x hx
  obtain ⟨τ,hτ⟩ := forward_exists a b
  obtain ⟨h₁,h₂⟩ := hτ.split hx
  have h₂' : Forward (-τ) b x := by
    rcases h₂ with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact Or.inr ⟨rfl,h⟩
    · exact Or.inl ⟨neg_neg _,h⟩
  have h₃ := uIcc_subset_uIcc left_mem_uIcc hx
  have h₄ := uIcc_subset_uIcc right_mem_uIcc hx
  have he := (ac_upper_shift h₁ (hf.mono h₃) (hg.mono h₃)
    (ae_restrict_of_ae_restrict_of_subset h₃ hd)).trans
    (mul_le_mul_of_nonneg_left (subinterval_length left_mem_uIcc hx) hp)
  have he' := (ac_upper_shift h₂' (hf.mono h₄) (hg.mono h₄)
    (ae_restrict_of_ae_restrict_of_subset h₄ hd)).trans
    (mul_le_mul_of_nonneg_left (subinterval_length right_mem_uIcc hx) hp)
  rw [ha,ha'] at he
  rw [hb,hb'] at he'
  linarith

end SwitchSystem
end Fuller
