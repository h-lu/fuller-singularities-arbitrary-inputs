module

public import Fuller.Small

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

def gap (S : SwitchSystem X k) (w : X → E k) (z : X) : ℝ :=
  S.r z - ⟪w z,S.h z⟫

def dgap (S : SwitchSystem X k) (w : X → E k) (z : X) (v : E k) : ℝ :=
  ⟪v-w z,S.dh z v⟫ - ⟪S.L w z v,S.h z⟫

variable {w : X → E k} {δ : ℝ}

theorem r_nonneg (S : SwitchSystem X k) (z : X) : 0 ≤ S.r z := norm_nonneg _

theorem gap_zero (w : X → E k) (h : S.h z = 0) : S.gap w z = 0 := by
  simp [gap,r,h]

theorem gap_le (hw : ‖w z‖ ≤ 1) : S.gap w z ≤ 2 * S.r z := by
  have hi := (abs_real_inner_le_norm (w z) (S.h z)).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  unfold gap r
  linarith [neg_le_abs ⟪w z,S.h z⟫]

theorem le_gap (hw : ‖w z‖ ≤ 1 - δ) : δ * S.r z ≤ S.gap w z := by
  have hi := (abs_real_inner_le_norm (w z) (S.h z)).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  unfold gap r
  linarith [le_abs_self ⟪w z,S.h z⟫]

theorem Ready.dgap (hr : S.Ready z) (w : X → E k) (v : E k) :
    S.dgap w z v = ⟪v - w z,S.dh z (w z)⟫ - ⟪S.L w z v,S.h z⟫ := by
  have e : S.dh z v = S.dh z (w z) - S.H z (v-w z) := by
    rw [SwitchSystem.dh,SwitchSystem.dh,map_sub]; abel
  rw [SwitchSystem.dgap,e,inner_sub_right,hr.skew.self,sub_zero]

theorem Arc.gap_deriv (h : S.Arc γ u a b) (hw : ∀ x ∈ uIcc a b, ContDiffAt ℝ ∞ w (γ x)) :
    AbsolutelyContinuousOnInterval (S.gap w ∘ γ) a b ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b),
      deriv (S.gap w ∘ γ) x = S.dgap w (γ x) (u x) := by
  have hc := ac_comp (g := fun y => ⟪w y,S.h y⟫) h.ac
    (fun x hx => (hw x hx).inner ℝ (h.ready x hx).dh)
  refine ⟨h.r_ac.sub hc,?_⟩
  filter_upwards [h.derivs,(h.comp hw).2] with x hd hw'
  have he := hd.2.2.2.sub (hw'.inner ℝ hd.2.2.1)
  rw [dgap,L,inner_sub_left,sub_sub]
  exact he.deriv

omit [NormedSpace ℝ X] in
theorem uniform_bound {Y : Type*} [NormedAddCommGroup Y] {G : X → E k → Y}
    (hg : ∀ v : E k, ContinuousAt (Function.uncurry G) (z,v)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 z, ∀ v : E k, ‖v‖ ≤ 1 → ‖G y v‖ ≤ C := by
  have hb := isCompact_closedBall (0 : E k) 1
  have hc : Continuous (G z) := continuous_iff_continuousAt.mpr fun v =>
    (hg v).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  obtain ⟨B,hB⟩ := hb.exists_bound_of_continuousOn hc.continuousOn
  let C := max 1 (B+1)
  refine ⟨C,le_max_left ..,?_⟩
  have hh : ∀ᶠ y in 𝓝 z, ∀ v ∈ Metric.closedBall (0 : E k) 1, ‖G y v‖ < C := by
    apply hb.eventually_forall_of_forall_eventually
    intro v hv
    exact (hg v).norm.eventually (gt_mem_nhds
      (((hB v hv).trans_lt (lt_add_one B)).trans_le (le_max_right ..)))
  filter_upwards [hh] with y hy v hv
  exact (hy v (by simpa using hv)).le

theorem Ready.uniform_L {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y}
    (hr : S.Ready z) (hg : ContDiffAt ℝ ∞ g z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 z, ∀ v : E k, ‖v‖ ≤ 1 → ‖S.L g y v‖ ≤ C :=
  uniform_bound fun v => (hr.L_smooth hg v).continuousAt

end SwitchSystem
end Fuller
