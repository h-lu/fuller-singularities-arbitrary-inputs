module

public import Fuller.Pseudo
public import Fuller.ReturnFilter
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

/-- Local coordinate coefficients. In the application the state here is the
pair of position and costate and the two velocity coefficients come from all
the columns of the Hamiltonian vector field. -/
structure SwitchSystem (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) where
  f : X → X
  B : X → E k →L[ℝ] X
  h : X → E k
  a : X → E k
  H : X → E k →L[ℝ] E k

namespace SwitchSystem
open Geometry
open scoped RealInnerProductSpace Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
  {S : SwitchSystem X k} {u : ℝ → E k} {γ : ℝ → X} {z : X} {v : E k}
  {a b t : ℝ}

def V (S : SwitchSystem X k) (z : X) (v : E k) : X := S.f z + S.B z v

def dh (S : SwitchSystem X k) (z : X) (v : E k) : E k := S.a z - S.H z v

def r (S : SwitchSystem X k) (z : X) : ℝ := ‖S.h z‖

/-- Local identities verified on the open coordinate domain. -/
structure Ready (S : SwitchSystem X k) (z : X) : Prop where
  df : ContDiffAt ℝ ∞ S.f z
  dB : ContDiffAt ℝ ∞ S.B z
  dh : ContDiffAt ℝ ∞ S.h z
  da : ContDiffAt ℝ ∞ S.a z
  dH : ContDiffAt ℝ ∞ S.H z
  skew : Skew (S.H z)
  rate : ∀ v, fderiv ℝ S.h z (S.V z v) = S.dh z v

theorem Ready.flow (hz : S.Ready z) (v : E k) :
    ContDiffAt ℝ ∞ (Function.uncurry S.V) (z,v) :=
  (hz.df.comp _ contDiffAt_fst).add ((hz.dB.comp _ contDiffAt_fst).clm_apply contDiffAt_snd)

theorem Ready.loop {w : X → E k} (hz : S.Ready z) (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun y => S.V y (w y)) z :=
  hz.df.add (hz.dB.clm_apply hw)

def Max (h v : E k) : Prop := ‖v‖ ≤ 1 ∧ ∀ w : E k, ‖w‖ ≤ 1 → ⟪h,w⟫ ≤ ⟪h,v⟫

theorem Max.eq {h : E k} (hm : Max h v) (hn : h ≠ 0) : v = NormedSpace.normalize h :=
  ball_maximizer hn hm.1 hm.2

theorem support_le (h : E k) (hv : ‖v‖ ≤ 1) : ⟪v,h⟫ ≤ ‖h‖ := by
  calc
    _ ≤ ‖v‖ * ‖h‖ := (le_abs_self _).trans (abs_real_inner_le_norm ..)
    _ ≤ 1 * ‖h‖ := by gcongr
    _ = _ := one_mul _

theorem Max.support {h : E k} (hm : Max h v) : ⟪v,h⟫ = ‖h‖ := by
  by_cases hh : h = 0
  · simp [hh]
  rw [hm.eq hh,NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
    ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh),one_mul]

/-- The support gap for a *fixed* v has a minimum. This proves the derivative
formula also at zeros, without differentiating the maximizing control. -/
theorem Max.norm_derivative {g : ℝ → E k} {w : E k}
    (hm : Max (g t) v) (hg : HasDerivAt g w t)
    (hr : DifferentiableAt ℝ (fun x => ‖g x‖) t) :
    HasDerivAt (fun x => ‖g x‖) ⟪v,w⟫ t := by
  have hmin : IsLocalMin (fun x => ‖g x‖ - ⟪v,g x⟫) t := by
    filter_upwards with y
    change ‖g t‖ - ⟪v,g t⟫ ≤ ‖g y‖ - ⟪v,g y⟫
    rw [hm.support,sub_self]
    exact sub_nonneg.mpr (support_le _ hm.1)
  have hd := hmin.hasDerivAt_eq_zero (hr.hasDerivAt.sub ((hasDerivAt_const t v).inner ℝ hg))
  rw [inner_zero_left,add_zero,sub_eq_zero] at hd
  exact hd ▸ hr.hasDerivAt

theorem ac_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} (ha : AbsolutelyContinuousOnInterval γ a b)
    (hg : ∀ x ∈ uIcc a b, ContDiffAt ℝ ∞ g (γ x)) :
    AbsolutelyContinuousOnInterval (g ∘ γ) a b := by
  have hc := isCompact_uIcc.image_of_continuousOn ha.continuousOn
  have hl : LocallyLipschitzOn (γ '' uIcc a b) g := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨C,D,hD,h⟩ := ((hg y hy).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
    exact ⟨C,D,mem_nhdsWithin_of_mem_nhds hD,h⟩
  obtain ⟨C,h⟩ := hl.exists_lipschitzOnWith_of_compact hc
  exact h.comp_absolutelyContinuousOnInterval (mapsTo_image ..) ha

structure Arc (S : SwitchSystem X k) (γ : ℝ → X) (u : ℝ → E k) (a b : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval γ a b
  ready : ∀ x ∈ uIcc a b, S.Ready (γ x)
  eqn : ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt γ (S.V (γ x) (u x)) x ∧ Max (S.h (γ x)) (u x)

theorem Arc.mono {c d : ℝ} (h : S.Arc γ u a b) (hs : uIcc c d ⊆ uIcc a b) :
    S.Arc γ u c d :=
  ⟨h.ac.mono hs, fun x hx => h.ready x (hs hx), ae_restrict_of_ae_restrict_of_subset hs h.eqn⟩

theorem Arc.h_ac (h : S.Arc γ u a b) : AbsolutelyContinuousOnInterval (S.h ∘ γ) a b :=
  ac_comp h.ac fun x hx => (h.ready x hx).dh

theorem Arc.r_ac (h : S.Arc γ u a b) : AbsolutelyContinuousOnInterval (S.r ∘ γ) a b :=
  lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval h.h_ac

theorem Arc.derivs (h : S.Arc γ u a b) :
    ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt γ (S.V (γ x) (u x)) x ∧ Max (S.h (γ x)) (u x) ∧
      HasDerivAt (S.h ∘ γ) (S.dh (γ x) (u x)) x ∧
      HasDerivAt (S.r ∘ γ) ⟪u x,S.dh (γ x) (u x)⟫ x := by
  filter_upwards [ae_restrict_mem measurableSet_uIcc,h.eqn,
    (ae_restrict_iff' measurableSet_uIcc).mpr h.r_ac.ae_differentiableAt] with x hx h₁ h₂
  have hr := h.ready x hx
  have hd := (hr.dh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x h₁.1
  rw [hr.rate] at hd
  exact ⟨h₁.1,h₁.2,hd,h₁.2.norm_derivative hd h₂⟩

end SwitchSystem
end Fuller
