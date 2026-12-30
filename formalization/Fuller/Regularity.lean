module

public import Fuller.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

open scoped Interval

section Integrals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {a b : ℝ} {γ g : ℝ → X}

/-- An a.e. equation with a continuous right hand side gives a derivative
at *every* time, taken from within the interval at each endpoint. -/
theorem ac_derivative (hab : a ≤ b) (hac : AbsolutelyContinuousOnInterval γ a b)
    (hg : ContinuousOn g (Icc a b))
    (heq : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivWithinAt γ (g x) (Icc a b) x) :
    ∀ x ∈ Icc a b, HasDerivWithinAt γ (g x) (Icc a b) x := by
  let G := IccExtend hab ((Icc a b).domRestrict g)
  have hc : Continuous G := continuous_IccExtend_iff.mpr hg.domRestrict
  have hag (x) (hx : x ∈ Icc a b) : G x = g x :=
    IccExtend_of_mem hab _ hx
  let P := fun x => ∫ t in a..x, G t
  have hP (x) : HasDerivAt P (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp1 : ContDiff ℝ 1 P := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hP x).differentiableAt, (funext fun x => (hP x).deriv).symm ▸ hc⟩
  have hsub : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (γ - P) 0 x := by
    have hne (z : ℝ) : ∀ᵐ x : ℝ, x ≠ z := ae_iff.mpr (by simp)
    rw [uIcc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp heq, hne a, hne b] with x hx hxa hxb hxab
    have hx' := (hx hxab).hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne hxab.1 (Ne.symm hxa))
      (lt_of_le_of_ne hxab.2 hxb))
    simpa only [hag x hxab, sub_self] using hx'.sub (hP x)
  obtain ⟨c, hcst⟩ := (hac.sub hp1.contDiffOn.absolutelyContinuousOnInterval).const_of_ae_hasDerivAt_zero hsub
  rw [uIcc_of_le hab] at hcst
  intro x hx
  rw [← hag x hx]
  apply ((hP x).const_add c).hasDerivWithinAt.congr_of_mem _ hx
  exact fun y hy => (sub_eq_iff_eq_add.mp (hcst y hy))

/-- Bootstrap an absolutely continuous solution of a smooth autonomous
equation, on the whole closed interval where the field is smooth. -/
theorem ac_smooth_ode (hab : a < b) (hac : AbsolutelyContinuousOnInterval γ a b)
    {V : X → X} {D : Set X} (hV : ContDiffOn ℝ ∞ V D) (hγ : MapsTo γ (Icc a b) D)
    (heq : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivWithinAt γ (V (γ x)) (Icc a b) x) :
    ContDiffOn ℝ ∞ γ (Icc a b) := by
  have hc : ContinuousOn γ (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hac.continuousOn
  have hd := ac_derivative hab.le hac (hV.continuousOn.comp hc hγ) heq
  have hu := uniqueDiffOn_Icc hab
  apply contDiffOn_infty.mpr
  intro m
  induction m with
  | zero => exact contDiffOn_zero.mpr hc
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
    exact ((hV.of_le (by simp)).comp ih hγ).congr fun x hx => (hd x hx).derivWithin (hu x hx)

end Integrals

end Fuller
