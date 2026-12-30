module

public import Fuller.ChartSystem
public import Fuller.Correction

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}
variable {a : M} {z : Phase n} {e : Phase n → E k} {w : E k}

open Geometry SwitchSystem
open scoped RealInnerProductSpace

/-- The derivative in the return argument is the frozen residual in the
reviewed second jet. The differentiation of the moving kernel is included. -/
theorem chart_alphaRate (hz : z.1 ∈ (chartAt (E n) a).target)
    (hs : ∀ᶠ y in 𝓝 z, (chartSystem f a).Simple e y)
    (hw : goh (evalLift 1 f a z) w = drift (evalLift 1 f a z)) (v : E k) :
    (chartSystem f a).L ((chartSystem f a).α e) z v =
      alphaRate (evalLift 2 f a z) (e z) w v := by
  let R := fun Y : Lift n k 1 => drift Y - goh Y w
  have hd : Differentiable ℝ R := (residual_fixed w).differentiable (by simp)
  rw [alpha_residual hs (w := w) hw,L,chartSystem_V f hz,alphaRate,truncate_eval]
  change ⟪e z,fderiv ℝ (R ∘ evalLift 1 f a) z (flowRhs f a v z)⟫ = _
  rw [fderiv_comp z (hd _) ((eval_smooth f hz 1).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,total_eq f hz]

theorem chart_endpoint (hz : z.1 ∈ (chartAt (E n) a).target)
    (hs : ∀ᶠ y in 𝓝 z, (chartSystem f a).Simple e y)
    (hw : center (evalLift 1 f a z) w)
    (hr : endpointEquation ((chartSystem f a).bRate e z) ((chartSystem f a).cRate e z)
      ((chartSystem f a).ρ e z)) : endpoint (evalLift 2 f a z) w := by
  let S := chartSystem f a
  have h := hs.self_of_nhds
  have hw' : S.w e z = w := pseudo_center h.dim h.unit h.ker hw
  have hb : S.bRate e z = alphaRate (evalLift 2 f a z) (e z) w w := by
    rw [bRate,hw']
    exact chart_alphaRate hz hs hw.1 w
  have hc : S.cRate e z = alphaRate (evalLift 2 f a z) (e z) w (w + e z) - S.bRate e z := by
    rw [← chart_alphaRate hz hs hw.1, L_add,cRate, bRate,hw',add_sub_cancel_left]
  have hρ : S.ρ e z = Real.sqrt (1 - ‖w‖ ^ 2) := by rw [ρ,hw']
  have ha : ⟪e z,drift (evalLift 1 f a z)⟫ = 0 := by
    rw [← hw.1]
    exact kernel_orth h.skew h.ker _
  refine ⟨e z,h.unit,h.ker,ha,?_⟩
  change endpointEquation (S.bRate e z) (S.cRate e z) (S.ρ e z) at hr
  rw [hc,hb,hρ] at hr
  exact hr

end Fuller
