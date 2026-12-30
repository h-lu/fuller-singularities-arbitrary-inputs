module

public import Fuller.Estimates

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

variable {σ η : ℝ}

theorem tip_close {w : X → E k} (hw : ‖w z‖ = 1) (hn : S.h z ≠ 0)
    (hg : S.gap w z ≤ η * S.r z) :
    dist (NormedSpace.normalize (S.h z)) (w z) ^ 2 ≤ 2 * η := by
  have hp := norm_pos_iff.mpr hn
  rw [dist_eq_norm,norm_sub_sq_real,NormedSpace.norm_normalize hn,hw,one_pow,
    real_inner_comm (w z),NormedSpace.normalize,real_inner_smul_right]
  apply le_of_mul_le_mul_left _ hp
  unfold gap r at hg
  have hh := mul_inv_cancel₀ hp.ne'
  linarith only [hg,congrArg (fun x => x*⟪w z,S.h z⟫) hh]

theorem Interior.tip_separation (h : S.Interior e z) (hz : S.h z = 0)
    (hy : S.y e z = 0) (hσ : |σ| = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ x in 𝓝 z, S.Interior e x → S.h x ≠ 0 →
      S.compensated e σ x ≤ η * S.r x →
      S.L (S.y e) x (NormedSpace.normalize (S.h x)) ≠ 0 := by
  have hn := (h.toReady.L_smooth h.dy (S.tip e σ z)).continuousAt.eventually_ne
    (h.tip_rate hσ hz)
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff.mp hn
  let η := ε ^ 2 / 32
  have hp : 0 < η := by unfold η; positivity
  have ht := (h.dtip σ).continuousAt
  have hA := (h.dadjust σ).continuousAt.norm
  have hA' : ‖S.adjustment e σ z‖ < η := by rw [adjustment_zero hy,norm_zero]; exact hp
  refine ⟨η,hp,?_⟩
  filter_upwards [Metric.ball_mem_nhds z he,ht.eventually (Metric.ball_mem_nhds _ (half_pos he)),
    hA.eventually (gt_mem_nhds hA')] with x hx htx hax hi hx' hg
  have hbound : S.gap (S.tip e σ) x ≤ 2 * η * S.r x := by
    have ha : S.adjustment e σ x (S.h x) ≤ η * S.r x :=
      (le_abs_self _).trans (((S.adjustment e σ x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hax.le (S.r_nonneg x)))
    unfold compensated at hg
    linarith only [hg,ha]
  have hdist := tip_close (hi.tip_norm hσ) hx' hbound
  have hnear : dist (NormedSpace.normalize (S.h x)) (S.tip e σ x) < ε/2 := by
    unfold η at hdist
    nlinarith [sq_pos_of_pos he]
  apply hε (y := (x,NormedSpace.normalize (S.h x)))
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨hx,(dist_triangle ..).trans_lt (by
    simpa only [add_halves] using add_lt_add hnear (show dist (S.tip e σ x) (S.tip e σ z) < ε/2
      from htx))⟩

theorem Interior.separation_both (h : S.Interior e z) (hz : S.h z = 0)
    (hy : S.y e z = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ x in 𝓝 z, ∀ σ : ℝ, |σ| = 1 → S.Interior e x → S.h x ≠ 0 →
      S.compensated e σ x ≤ η * S.r x →
      S.L (S.y e) x (NormedSpace.normalize (S.h x)) ≠ 0 := by
  obtain ⟨a,ha,h₁⟩ := h.tip_separation hz hy abs_one
  obtain ⟨b,hb,h₂⟩ := h.tip_separation hz hy (show |(-1:ℝ)| = 1 by simp)
  refine ⟨min a b,lt_min ha hb,?_⟩
  filter_upwards [h₁,h₂] with x hx hy σ hσ hi hn hg
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
  · exact hx hi hn (hg.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (S.r_nonneg _)))
  · exact hy hi hn (hg.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (S.r_nonneg _)))

end SwitchSystem
end Fuller
