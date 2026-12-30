module

public import Fuller.Peak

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

variable {K p m η : ℝ}

theorem peak_arithmetic {E R : ℝ} (hk : 1 ≤ K) (hm : 0 ≤ m) (hp : 2*K*p ≤ 1)
    (hE : |E| ≤ p*m) (hR : m ≤ K * (|E| + R)) : m ≤ 2*K*R := by
  have hK : 0 ≤ K := by linarith
  linarith only [hR,mul_le_mul_of_nonneg_left hE hK,mul_le_mul_of_nonneg_right hp hm]

variable [CompleteSpace X]

theorem Arc.zero_at_return (h : S.Arc γ u a b)
    (hb : ∀ x ∈ uIcc a b, S.Estimates e K (γ x)) (hk : 1 ≤ K)
    (hz : S.h (γ a) = 0) (hy : S.y e (γ a) = 0) (hz' : S.h (γ b) = 0)
    (hp : p = 2*K*|b-a|) (hl : p ≤ 1) (hl' : 2*K*p ≤ 1)
    (hl'' : (2*K+1)*p*(2*K) ≤ η)
    (hs : ∀ x ∈ uIcc a b, ∀ σ : ℝ, |σ| = 1 → S.Interior e (γ x) → S.h (γ x) ≠ 0 →
      S.compensated e σ (γ x) ≤ η * S.r (γ x) →
      S.L (S.y e) (γ x) (NormedSpace.normalize (S.h (γ x))) ≠ 0) :
    ∀ x ∈ uIcc a b, S.h (γ x) = 0 := by
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hk
  have hp' : 0 ≤ p := hp.symm ▸ by positivity
  obtain ⟨t,ht,hmax⟩ := abs_max (h.comp (fun x hx => (hb x hx).regular.dy)).1
  let m := S.y e (γ t) ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have hM (x) (hx : x ∈ uIcc a b) : S.y e (γ x)^2 ≤ m := by
    simpa only [Function.comp_apply,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmax x hx) 2
  have hE : ∀ x ∈ uIcc a b, |S.energy e (γ x)| ≤ p*m := by
    rw [hp] at hl ⊢
    exact h.energy_estimate hb hk hz hy hM hl
  by_cases h₀ : m = 0
  · intro x hx
    have hy' := hM x hx
    have he := hE x hx
    rw [h₀,mul_zero] at he
    rw [h₀] at hy'
    have hr := (hb x hx).lower
    unfold measureGap at hr
    exact norm_le_zero_iff.mp (hr.trans (mul_nonpos_of_nonneg_of_nonpos hK.le (add_nonpos he hy')))
  have hr := peak_arithmetic hk hm hl' (hE t ht) (hb t ht).upper
  have hn : S.h (γ t) ≠ 0 := by
    intro h'
    rw [r,h',norm_zero,mul_zero] at hr
    exact h₀ (le_antisymm hr hm)
  have ht' := uIcc_interior ht (fun he => hn (he.symm ▸ hz)) (fun he => hn (he.symm ▸ hz'))
  obtain ⟨σ,hσ,hD⟩ := h.edge_estimate hb hk hy ht hM hp hl hE
  have hD' : S.compensated e σ (γ t) ≤ η * S.r (γ t) := by
    apply hD.trans
    apply (mul_le_mul_of_nonneg_left hr (show 0 ≤ (2*K+1)*p by positivity)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl'' (S.r_nonneg _)
  have hne := hs _ ht σ hσ (hb t ht).regular hn hD'
  have hdt := ((hb t ht).regular.dy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _
    (h.off_zero ht' hn)
  exact (hne (peak_stationary ht' hmax hdt)).elim

theorem Arc.interior_regular (h : S.Arc γ u a b) (ht : t ∈ uIcc a b)
    (hz : S.h (γ t) = 0) (hy : S.y e (γ t) = 0)
    (hi : ∀ᶠ z in 𝓝 (γ t), S.Interior e z) (T : ℝ) :
    ∀ᶠ c in 𝓝[uIcc a b] t, S.h (γ c) = 0 → ∀ x, uIcc t c ∈ 𝓝 x → SmoothNear T u x := by
  obtain ⟨K,hk,hb⟩ := estimates_near hi
  obtain ⟨η,hη,hs⟩ := hi.self_of_nhds.separation_both hz hy
  filter_upwards [self_mem_nhdsWithin,h.near ht hb,h.near ht hs,
    eventually_short (2*K) one_pos,eventually_short (2*K*(2*K)) one_pos,
    eventually_short ((2*K+1)*(2*K)*(2*K)) hη] with c hc hc₁ hc₂ h₁ h₂ h₃ h₀ x hx
  have h' := h.mono (uIcc_subset_uIcc ht hc)
  apply h'.smooth_on_singular (fun y hy => (hc₁ y hy).regular) _ hx
  exact h'.zero_at_return hc₁ hk hz hy h₀ rfl h₁.le (by linarith only [h₂])
    (by linarith only [h₃]) hc₂

end SwitchSystem
end Fuller
