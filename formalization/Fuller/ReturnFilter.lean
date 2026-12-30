module

public import Fuller.Integral
public import Fuller.OffZero
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

open scoped Interval

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k : ℕ} {t T : ℝ} {D : Set ℝ} {u : ℝ → E k} {ℒ : Filter ℝ}

/-- Choose a limit of signed interval averages along *other* visits, with
a single refinement of the filter that works for every smooth observable. -/
theorem Admissible.average_limit (hu : Admissible T u) (hD : D ⊆ Icc 0 T)
    (ht : t ∈ D) (ha : AccPt t (𝓟 D)) :
    ∃ (v : E k) (ℒ : Filter ℝ), ‖v‖ ≤ 1 ∧ ℒ.NeBot ∧ ℒ ≤ 𝓝[D \ {t}] t ∧
      Tendsto (controlAverage u t) ℒ (𝓝 v) := by
  have := accPt_principal_iff_nhdsWithin.mp ha
  have hb : Tendsto (controlAverage u t) (𝓝[D \ {t}] t) (𝓟 (Metric.closedBall 0 1)) := by
    apply tendsto_principal.mpr
    filter_upwards [self_mem_nhdsWithin] with b h
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hu.norm_controlAverage (hD ht) (hD h.1)
  obtain ⟨v,hv,hc⟩ := isCompact_closedBall _ _ hb
  obtain ⟨s,hs,hs'⟩ := (show MapClusterPt v (𝓝[D \ {t}] t) (controlAverage u t) from hc).exists_seq_tendsto
  refine ⟨v, map s atTop, ?_, inferInstance, hs', tendsto_map'_iff.mpr hs⟩
  simpa using hv

theorem slope_limit {γ : ℝ → X} {v : X} (hℒ : ℒ ≤ 𝓝[D \ {t}] t)
    (hd : HasDerivAtFilter γ v (ℒ ×ˢ pure t)) :
    Tendsto (slope γ t) ℒ (𝓝 v) := by
  have h : {t}ᶜ ∈ ℒ := hℒ (mem_of_superset self_mem_nhdsWithin fun _ hx => hx.2)
  exact (hasDerivAtFilter_iff_tendsto_slope.mp hd).mono_left
    (le_inf le_rfl (le_principal_iff.mpr h))

theorem compose_direction {γ : ℝ → X} {v : X} {G : X → Y} {L : X →L[ℝ] Y}
    (hℒ : ℒ ≤ 𝓝 t) (hd : HasDerivAtFilter γ v (ℒ ×ˢ pure t)) (hG : HasFDerivAt G L (γ t)) :
    HasDerivAtFilter (G ∘ γ) (L v) (ℒ ×ˢ pure t) := by
  have hc := hd.hasFDerivAtFilter.tendsto_nhds hℒ
  simpa using (HasFDerivAtFilter.comp hG hd.hasFDerivAtFilter
    (hc.prodMap (tendsto_pure_pure _ _))).hasDerivAtFilter

theorem direction_zero [ℒ.NeBot] {γ : ℝ → X} {v : X} (hℒ : ℒ ≤ 𝓝[D \ {t}] t)
    (hd : HasDerivAtFilter γ v (ℒ ×ˢ pure t)) (hg : ∀ᶠ b in ℒ, γ b = γ t) : v = 0 := by
  refine tendsto_nhds_unique (slope_limit hℒ hd) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hg] with b hb
  simp [slope_def_module,hb]

theorem slope_estimate {γ d : ℝ → X} [CompleteSpace X] {w : X} {L : E k →L[ℝ] X}
    {b C : ℝ} (hbt : b ≠ t) (hu : IntervalIntegrable u volume t b)
    (hac : AbsolutelyContinuousOnInterval γ t b)
    (hd : ∀ᵐ x ∂volume.restrict (uIcc t b), HasDerivAt γ (d x) x)
    (he : ∀ᵐ x ∂volume.restrict (uIcc t b), ‖d x - (w + L (u x))‖ ≤ C) :
    dist (w + L (controlAverage u t b)) (slope γ t b) ≤ C := by
  have hi := ac_integral_error hac (intervalIntegrable_const.add (intervalIntegrable_clm L hu)) hd he
  rw [integral_affine hu w L] at hi
  rw [dist_comm, dist_eq_norm, slope_def_module, ← mul_le_mul_iff_right₀ (abs_pos.mpr
    (sub_ne_zero.mpr hbt)), ← Real.norm_eq_abs, ← norm_smul, smul_sub,
    smul_inv_smul₀ (sub_ne_zero.mpr hbt), mul_comm, Real.norm_eq_abs]
  exact hi

/-- Return derivative for a continuous controlled equation, affine in the
control at the base point. No condition on the intervening visits is used. -/
theorem ac_return_direction [CompleteSpace X]
    {γ : ℝ → X} {V : X → E k → X} {w : X} {L : E k →L[ℝ] X}
    {v : E k} {s b : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hℒ : ℒ ≤ 𝓝[Icc 0 T \ {t}] t)
    (hu : Admissible T u) (hv : Tendsto (controlAverage u t) ℒ (𝓝 v))
    (hn : Icc s b ∈ 𝓝[Icc 0 T] t) (hac : AbsolutelyContinuousOnInterval γ s b)
    (hd : ∀ᵐ x ∂volume.restrict (Icc s b), HasDerivAt γ (V (γ x) (u x)) x)
    (hc : ∀ y : E k, ContinuousAt (Function.uncurry V) (γ t,y))
    (ha : ∀ y : E k, V (γ t) y = w + L y) :
    HasDerivAtFilter γ (V (γ t) v) (ℒ ×ˢ pure t) := by
  have hle := hℒ.trans (nhdsWithin_mono t (sdiff_subset (s := Icc 0 T) (t := {t})))
  have ht' := mem_of_mem_nhdsWithin ht hn
  have hab := ht'.1.trans ht'.2
  have hγ : ContinuousWithinAt γ (Icc 0 T) t := by
    have h : ContinuousOn γ (Icc s b) := by simpa [uIcc_of_le hab] using hac.continuousOn
    exact (h t ht').mono_of_mem_nhdsWithin hn
  rw [ha v, hasDerivAtFilter_iff_tendsto_slope]
  refine Tendsto.mono_left ?_ (inf_le_left (a := ℒ))
  refine (tendsto_const_nhds.add (L.continuous.continuousAt.tendsto.comp hv)).congr_dist ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  have herr : ∀ᶠ z in 𝓝 (γ t), ∀ y ∈ Metric.closedBall (0 : E k) 1,
      ‖V z y - (w + L y)‖ < δ := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro y _
    have hm : ContinuousAt (fun z : X × E k => ‖V z.1 z.2 - (w + L z.2)‖) (γ t,y) :=
      ((hc y).sub (continuousAt_const.add (L.continuous.continuousAt.comp continuousAt_snd))).norm
    exact hm.eventually (gt_mem_nhds (by simpa [ha] using hδ))
  obtain ⟨a,c,ha',hac',hc',hn',hsub⟩ := local_time_box hT ht (inter_mem hn (hγ.eventually herr))
  have htt := mem_of_mem_nhdsWithin ht hn'
  filter_upwards [hle hn', hℒ self_mem_nhdsWithin] with r hr hrt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hsub' := uIcc_subset_Icc htt hr
  have hs : uIcc t r ⊆ Icc s b := fun _ hx => (hsub (hsub' hx)).1
  have hu' := hsub'.trans (Icc_subset_Icc ha' hc')
  refine lt_of_le_of_lt (slope_estimate (d := fun x => V (γ x) (u x)) hrt.2
    (hu.intervalIntegrable ht hrt.1) (hac.mono (by rwa [uIcc_of_le hab]))
    (ae_restrict_of_ae_restrict_of_subset hs hd) ?_) hδε
  filter_upwards [ae_restrict_mem measurableSet_uIcc, ae_restrict_of_ae_restrict_of_subset hu' hu.2]
    with x hx hux
  exact ((hsub (hsub' hx)).2 (u x) (by simpa using hux)).le

end Fuller
