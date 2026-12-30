module

public import Fuller.TipSeparation
public import Fuller.LastZero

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

variable {K p m : ℝ}

theorem Arc.energy_estimate (h : S.Arc γ u a b)
    (hb : ∀ x ∈ uIcc a b, S.Estimates e K (γ x)) (hk : 1 ≤ K)
    (hz : S.h (γ a) = 0) (hy : S.y e (γ a) = 0)
    (hm : ∀ x ∈ uIcc a b, S.y e (γ x) ^ 2 ≤ m) (hl : 2*K*|b-a| ≤ 1) :
    ∀ x ∈ uIcc a b, |S.energy e (γ x)| ≤ 2*K*|b-a| * m := by
  have hK : 0 ≤ K := by linarith
  obtain ⟨ha,hd⟩ := h.energy_deriv (fun x hx => (hb x hx).regular)
  refine ac_small (f := S.energy e ∘ γ) (D := m) ha (energy_zero hz hy)
    ((sq_nonneg _).trans (hm _ left_mem_uIcc)) hK hl ?_
  filter_upwards [hd,h.eqn,ae_restrict_mem measurableSet_uIcc] with x hx he hxi
  rw [hx]
  exact ((hb x hxi).energy _ he.2.1).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hm x hxi) _) hK)

theorem Arc.edge_estimate (h : S.Arc γ u a b)
    (hb : ∀ x ∈ uIcc a b, S.Estimates e K (γ x)) (hk : 1 ≤ K)
    (hy : S.y e (γ a) = 0) (ht : t ∈ uIcc a b)
    (hm : ∀ x ∈ uIcc a b, S.y e (γ x) ^ 2 ≤ m)
    (hp : p = 2*K*|b-a|) (hl : p ≤ 1)
    (he : ∀ x ∈ uIcc a b, |S.energy e (γ x)| ≤ p*m) :
    ∃ σ : ℝ, |σ| = 1 ∧ S.compensated e σ (γ t) ≤ (2*K+1)*p*m := by
  have hK : 0 ≤ K := by linarith
  have hm' : 0 ≤ m := (sq_nonneg _).trans (hm _ ht)
  obtain ⟨τ,hτ⟩ := forward_exists a t
  obtain ⟨σ,hσ,hs⟩ := sign_exists (τ * S.y e (γ t))
  let g := fun x => τ * σ * S.y e (γ x)
  have hs' : 0 ≤ g t := by
    unfold g
    linarith only [hs,abs_nonneg (τ * S.y e (γ t))]
  have hc := (h.comp (fun x hx => (hb x hx).regular.dy)).1.continuousOn
  have h₁ := uIcc_subset_uIcc left_mem_uIcc ht
  have hgc : ContinuousOn g (uIcc a t) :=
    continuousOn_const.mul (hc.mono h₁)
  obtain ⟨x,hx,hx₀,hpos⟩ := last_zero hgc hτ (by simp [g,hy]) hs'
  have hyt : S.y e (γ x) = 0 :=
    (mul_eq_zero.mp hx₀).resolve_left (mul_ne_zero (abs_pos.mp (hτ.unit ▸ zero_lt_one))
      (abs_pos.mp (hσ ▸ zero_lt_one)))
  have h₂ := (uIcc_subset_uIcc hx right_mem_uIcc).trans h₁
  have hd₀ : S.compensated e σ (γ x) ≤ 2*K*(p*m) := by
    rw [compensated,adjustment_zero hyt,zero_apply,sub_zero]
    have hr := (hb x (h₁ hx)).lower
    rw [measureGap,hyt,zero_pow (by decide : 2 ≠ 0),add_zero] at hr
    apply (gap_le ((hb x (h₁ hx)).regular.tip_norm hσ).le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left
      (he _ (h₁ hx)) hK)) (by norm_num)
  obtain ⟨hd,hd'⟩ := h.edge_deriv (fun y hy => (hb y hy).regular) σ
  have hder : ∀ᵐ y ∂volume.restrict (uIcc x t),
      τ * deriv (S.compensated e σ ∘ γ) y ≤ 2*K*m := by
    filter_upwards [ae_restrict_mem measurableSet_uIcc,ae_restrict_of_ae_restrict_of_subset h₂ hd',
      ae_restrict_of_ae_restrict_of_subset h₂ h.eqn] with y hy hdy hu
    rw [hdy]
    apply ((hb _ (h₂ hy)).edge _ hu.2.1 _ _ hσ hτ.unit (hpos y hy)).trans
    have hg : S.measureGap e (γ y) ≤ 2*m := by
      unfold measureGap
      linarith only [he y (h₂ hy),hm y (h₂ hy),mul_le_mul_of_nonneg_right hl hm']
    linarith only [mul_le_mul_of_nonneg_left hg hK]
  have hi := (ac_directed (hτ.split hx).2 (hd.mono h₂) hder).trans
    (mul_le_mul_of_nonneg_left (subinterval_length (h₁ hx) ht) (by positivity))
  simp only [Function.comp_apply] at hi
  refine ⟨σ,hσ,?_⟩
  rw [hp] at hd₀ ⊢
  linarith only [hi,hd₀]

end SwitchSystem
end Fuller
