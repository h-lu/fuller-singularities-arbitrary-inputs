module

public import Fuller.Coercivity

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

/-- Pointwise estimates with one common constant on a neighborhood. -/
structure Estimates (S : SwitchSystem X k) (e : X → E k) (K : ℝ) (z : X) : Prop where
  regular : S.Interior e z
  lower : S.r z ≤ K * S.measureGap e z
  upper : S.y e z ^ 2 ≤ K * (|S.energy e z| + S.r z)
  energy : ∀ v, ‖v‖ ≤ 1 → |S.denergy e z v| ≤ K * S.measureGap e z
  edge : ∀ v, ‖v‖ ≤ 1 → ∀ σ τ : ℝ, |σ| = 1 → |τ| = 1 → 0 ≤ τ * σ * S.y e z →
    τ * S.dcompensated e σ z v ≤ K * S.measureGap e z

omit [NormedSpace ℝ X] in
theorem upper_near {f : X → ℝ} (h : ContinuousAt f z) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 z, f y ≤ C := by
  exact ⟨max 1 (f z + 1),le_max_left ..,
    (h.eventually (gt_mem_nhds ((lt_add_one _).trans_le (le_max_right ..)))).mono
      fun _ hy => hy.le⟩

theorem estimates_near (hs : ∀ᶠ y in 𝓝 z, S.Interior e y) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ y in 𝓝 z, S.Estimates e K y := by
  have h := hs.self_of_nhds
  have c₁ : ContinuousAt (fun x => (1 + |S.weight e x|)/(1-‖S.singular e x‖)) z :=
    (continuousAt_const.add h.dweight.continuousAt.abs).div
      (continuousAt_const.sub h.dsingular.continuousAt.norm) (sub_pos.mpr h.singular_lt).ne'
  have c₂ : ContinuousAt (fun x => 2/|S.weight e x|) z :=
    continuousAt_const.div h.dweight.continuousAt.abs (abs_ne_zero.mpr h.weight_ne)
  obtain ⟨A,hA,ha⟩ := upper_near c₁
  obtain ⟨U,hU,hu⟩ := upper_near c₂
  obtain ⟨B,hB,hb⟩ := uniform_bound (G := S.energyRow e) h.energyRow_cont
  obtain ⟨C,hC,hc⟩ := h.toReady.uniform_L h.dweight
  obtain ⟨D,hD,hd⟩ := uniform_bound (G := S.edgeRow e 1) (h.edgeRow_cont _)
  obtain ⟨F,hF,hf⟩ := uniform_bound (G := S.edgeRow e (-1)) (h.edgeRow_cont _)
  let K := max (max A U) (max (B*A+C) (max D F * A))
  have hKA : A ≤ K := le_max_of_le_left (le_max_left ..)
  have hKU : U ≤ K := le_max_of_le_left (le_max_right ..)
  have hKE : B*A+C ≤ K := le_max_of_le_right (le_max_left ..)
  have hKD : max D F * A ≤ K := le_max_of_le_right (le_max_right ..)
  refine ⟨K,hA.trans hKA,?_⟩
  filter_upwards [hs,ha,hu,hb,hc,hd,hf] with x hx hax hux hbx hcx hdx hfx
  have hp := S.measureGap_nonneg e x
  have hr := hx.lower_gap.trans (mul_le_mul_of_nonneg_right hax hp)
  refine ⟨hx,hr.trans (mul_le_mul_of_nonneg_right hKA hp),?_,?_,?_⟩
  · exact hx.upper_gap.trans (mul_le_mul_of_nonneg_right (hux.trans hKU)
      (add_nonneg (abs_nonneg _) (S.r_nonneg x)))
  · intro v hv
    exact (hx.energy_bound hr (hbx v hv) (hcx v hv)).trans (mul_le_mul_of_nonneg_right hKE hp)
  · intro v hv σ τ hσ hτ hsign
    refine le_trans (hx.edge_bound hσ hτ hsign hv hr ?_) (mul_le_mul_of_nonneg_right hKD hp)
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hσ with rfl|rfl
    · exact (hdx _ hv).trans (le_max_left ..)
    · exact (hfx _ hv).trans (le_max_right ..)

end SwitchSystem
end Fuller
