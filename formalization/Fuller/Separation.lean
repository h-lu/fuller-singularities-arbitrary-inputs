module

public import Fuller.ReturnSmall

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

theorem sign_exists (b : ℝ) : ∃ σ : ℝ, |σ| = 1 ∧ σ * b = |b| := by
  rcases le_total 0 b with h|h
  · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
  · exact ⟨-1,by simp,by rw [neg_one_mul,abs_of_nonpos h]⟩

theorem rho_nonneg (S : SwitchSystem X k) (e : X → E k) (z : X) : 0 ≤ S.ρ e z :=
  Real.sqrt_nonneg _

theorem rho_sq (hw : ‖S.w e z‖ ≤ 1) : S.ρ e z ^ 2 = 1 - ‖S.w e z‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg (S.w e z)])

theorem Simple.support_bound (h : S.Simple e z) (hw : ‖S.w e z‖ ≤ 1)
    {d : ℝ} (hd : S.ρ e z ≤ d) (hv : ‖v‖ ≤ 1) :
    d * |ν e z v| ≤ S.supportRow e z (S.dh z v) + d^2 := by
  have h₁ := (h.nu_sq v).trans (h.dist_sq hv)
  rw [← rho_sq hw,← sq_abs] at h₁
  nlinarith only [h₁,sq_nonneg (d - |ν e z v|),pow_le_pow_left₀ (rho_nonneg S e z) hd 2]

theorem exists_longer {b c r : ℝ} (h : r*|c| < |b|) :
    ∃ d, r < d ∧ d * |c| < |b| := by
  have hn : ∀ᶠ t in 𝓝 r, t * |c| < |b| :=
    (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds h)
  have h' : ∀ᶠ t in 𝓝[>] r, r < t := self_mem_nhdsWithin
  exact (h'.and (hn.filter_mono nhdsWithin_le_nhds)).exists

theorem strict_acceleration {d b c σ ν D : ℝ} (hd : 0 < d)
    (hb : σ*b = |b|) (hs : |σ| = 1) (hv : d * |ν| ≤ D + d^2) :
    |b| - d * |c| ≤ σ * (b + ν*c) + (|c|/d) * D := by
  have hi := neg_le_abs (σ * (ν*c))
  rw [abs_mul,hs,one_mul,abs_mul] at hi
  rw [mul_add,hb]
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add d _ (_ * D),← mul_assoc d (_ / d),mul_div_cancel₀ _ hd.ne']
  linarith only [mul_le_mul_of_nonneg_left hv (abs_nonneg c),mul_le_mul_of_nonneg_left hi hd.le]

/-- A single strict bound valid even for the degenerate segment. The
linear form is fixed at the initial point. -/
theorem Simple.separation (h : S.Simple e z) (hw : ‖S.w e z‖ ≤ 1)
    (hb : S.ρ e z * |S.cRate e z| < |S.bRate e z|) :
    ∃ (σ δ : ℝ) (A : E k →L[ℝ] ℝ), |σ| = 1 ∧ 0 < δ ∧
      ∀ v : E k, ‖v‖ ≤ 1 → δ < σ * S.L (S.α e) z v + A (S.dh z v) := by
  obtain ⟨d,hd,hdb⟩ := exists_longer hb
  obtain ⟨σ,hσ,hs⟩ := sign_exists (S.bRate e z)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr hdb)
  refine ⟨σ,δ,σ • S.correction e z + (|S.cRate e z|/d) • S.supportRow e z,
    hσ,hδ,fun v hv => ?_⟩
  have hh := h.alpha_along (ν e z v)
  rw [← h.eliminate v,L_add] at hh
  change S.L (S.α e) z v + S.correction e z (S.dh z v) = _ at hh
  simp only [add_apply,smul_apply,smul_eq_mul]
  have hi := strict_acceleration ((rho_nonneg S e z).trans_lt hd) hs hσ
    (h.support_bound hw hd.le hv) (c := S.cRate e z)
  linarith only [hδ',hi,congrArg (fun y => σ*y) hh]

theorem Simple.acceleration_near (h : S.Simple e z) {σ δ : ℝ} {A : E k →L[ℝ] ℝ}
    (hg : ∀ v : E k, ‖v‖ ≤ 1 → δ < σ * S.L (S.α e) z v + A (S.dh z v)) :
    ∀ᶠ y in 𝓝 z, ∀ v : E k, ‖v‖ ≤ 1 → δ - (σ * S.L (S.α e) y v + A (S.dh y v)) < 0 := by
  apply near_strict
  · intro v
    exact continuousAt_const.sub ((continuousAt_const.mul
      (h.toReady.L_smooth h.dα v).continuousAt).add
        (A.continuous.continuousAt.comp (h.toReady.dh_cont v)))
  · exact fun v hv => sub_neg.mpr (hg v hv)

end SwitchSystem
end Fuller
