module

public import Fuller.NoRoot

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

structure Interior (S : SwitchSystem X k) (e : X → E k) (z : X) : Prop extends S.Simple e z where
  inside : ‖S.w e z‖ < 1
  strict : |S.bRate e z| < S.ρ e z * |S.cRate e z|

def root (S : SwitchSystem X k) (e : X → E k) (z : X) : ℝ := -S.bRate e z / S.cRate e z
def singular (S : SwitchSystem X k) (e : X → E k) (z : X) : E k :=
  S.along e z (S.root e z)
def weight (S : SwitchSystem X k) (e : X → E k) (z : X) : ℝ := 1 / (2 * S.cRate e z)
def tip (S : SwitchSystem X k) (e : X → E k) (σ : ℝ) (z : X) : E k :=
  S.along e z (σ * S.ρ e z)

theorem interior_near (hs : ∀ᶠ y in 𝓝 z, S.Simple e y) (hw : ‖S.w e z‖ ≤ 1)
    (hb : |S.bRate e z| < S.ρ e z * |S.cRate e z|) : ∀ᶠ y in 𝓝 z, S.Interior e y := by
  have h := hs.self_of_nhds
  have h₁ : ‖S.w e z‖ < 1 := hw.lt_of_ne fun he => by
    simp [ρ,he] at hb
    exact (abs_nonneg _).not_gt hb
  have hc : ContinuousAt (S.ρ e) z :=
    (continuousAt_const.sub (h.dw.continuousAt.norm.pow 2)).sqrt
  filter_upwards [hs,h.dw.continuousAt.norm.eventually (gt_mem_nhds h₁),
    (h.db.continuousAt.abs.eventually_lt (hc.mul h.dc.continuousAt.abs) hb)] with y hy h₂ h₃
  exact ⟨hy,h₂,h₃⟩

theorem Interior.cn (h : S.Interior e z) : S.cRate e z ≠ 0 := by
  intro hc
  have hb := h.strict
  rw [hc,abs_zero,mul_zero] at hb
  exact (abs_nonneg _).not_gt hb

theorem Interior.rp (h : S.Interior e z) : 0 < S.ρ e z := by
  exact Real.sqrt_pos.mpr (by nlinarith [h.inside,norm_nonneg (S.w e z)])

theorem Interior.dρ (h : S.Interior e z) : ContDiffAt ℝ ∞ (S.ρ e) z := by
  have hp : 0 < 1 - ‖S.w e z‖^2 := by nlinarith [h.inside,norm_nonneg (S.w e z)]
  have hc : ContDiffAt ℝ ∞ (fun y => ‖S.w e y‖^2) z := by
    simpa only [real_inner_self_eq_norm_sq] using h.dw.inner ℝ h.dw
  exact (contDiffAt_const.sub hc).sqrt hp.ne'

theorem Interior.droot (h : S.Interior e z) : ContDiffAt ℝ ∞ (S.root e) z :=
  h.db.neg.div h.dc h.cn

theorem Interior.dsingular (h : S.Interior e z) : ContDiffAt ℝ ∞ (S.singular e) z :=
  h.dw.add (h.droot.smul h.de)

theorem Interior.dweight (h : S.Interior e z) : ContDiffAt ℝ ∞ (S.weight e) z :=
  contDiffAt_const.div (contDiffAt_const.mul h.dc) (mul_ne_zero two_ne_zero h.cn)

theorem Interior.dtip (h : S.Interior e z) (σ : ℝ) : ContDiffAt ℝ ∞ (S.tip e σ) z :=
  h.dw.add ((contDiffAt_const.mul h.dρ).smul h.de)

theorem Interior.root_eq (h : S.Interior e z) :
    S.bRate e z + S.root e z * S.cRate e z = 0 := by
  rw [root,div_mul_cancel₀ _ h.cn,add_neg_cancel]

theorem Interior.root_lt (h : S.Interior e z) : |S.root e z| < S.ρ e z := by
  rw [root,abs_div,abs_neg,div_lt_iff₀ (abs_pos.mpr h.cn)]
  exact h.strict

theorem Interior.singular_lt (h : S.Interior e z) : ‖S.singular e z‖ < 1 := by
  have hn := h.along_norm (S.root e z)
  have hp := h.root_lt
  have hi := rho_sq h.inside.le
  unfold singular
  nlinarith only [hn,hi,sq_lt_sq.mpr (hp.trans_le (le_abs_self _))]

theorem Interior.tip_norm (h : S.Interior e z) {σ : ℝ} (hσ : |σ| = 1) :
    ‖S.tip e σ z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,tip,h.along_norm,mul_pow,
    ← sq_abs σ,hσ,rho_sq h.inside.le]
  ring

theorem Interior.weight_eq (h : S.Interior e z) :
    2 * S.weight e z * S.cRate e z = 1 := by
  unfold weight
  field_simp [h.cn]

theorem Interior.weight_ne (h : S.Interior e z) : S.weight e z ≠ 0 := by
  intro hw
  have he := h.weight_eq
  simp [hw] at he

theorem Interior.support (h : S.Interior e z) {σ : ℝ} (hσ : |σ| = 1)
    (hv : ‖v‖ ≤ 1) :
    σ * ν e z v - S.ρ e z ≤ S.supportRow e z (S.dh z v) / S.ρ e z := by
  have hi := (support_le v (h.tip_norm hσ).le).trans hv
  rw [tip,along,inner_add_left,real_inner_smul_left] at hi
  rw [le_div_iff₀ h.rp,h.support_eq]
  unfold ν
  linarith only [hi,rho_sq h.inside.le]

theorem Interior.tip_rate (h : S.Interior e z) {σ : ℝ} (hσ : |σ| = 1)
    (hz : S.h z = 0) : S.L (S.y e) z (S.tip e σ z) ≠ 0 := by
  rw [h.Ly,hz,map_zero,add_zero,tip,along]
  unfold ν
  rw [inner_add_right,h.orth,real_inner_smul_right,real_inner_self_eq_norm_sq,h.unit,
    one_pow,mul_one,zero_add]
  intro hh
  have he := congrArg abs (eq_neg_of_add_eq_zero_left hh)
  rw [abs_neg,abs_mul,abs_mul,hσ,one_mul,abs_of_pos h.rp] at he
  exact h.strict.ne he

end SwitchSystem
end Fuller
