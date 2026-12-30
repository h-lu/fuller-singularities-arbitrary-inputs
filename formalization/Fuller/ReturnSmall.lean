module

public import Fuller.Support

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

variable {δ : ℝ}

theorem dgap_const (w : E k) (S : SwitchSystem X k) (z : X) (v : E k) :
    S.dgap (fun _ => w) z v = ⟪v-w,S.dh z v⟫ := by
  simp [dgap,L]

theorem Arc.sublinear_interior {w : E k} (h : S.Arc γ u a b) (ht : t ∈ uIcc a b)
    (hz : S.h (γ t) = 0) (hw : ‖w‖ < 1) (hd : S.dh (γ t) w = 0) (hp : 0 < δ) :
    ∀ᶠ c in 𝓝[uIcc a b] t, ∀ x ∈ uIcc t c, S.r (γ x) ≤ δ * |c-t| := by
  let W := fun _ : X => w
  let ε := (1 - ‖w‖) * δ
  have he : 0 < ε := mul_pos (sub_pos.mpr hw) hp
  have hs := h.ready t ht
  have hl : ∀ᶠ z in 𝓝 (γ t), ∀ v, ‖v‖ ≤ 1 → |S.dgap W z v| - ε < 0 := by
    apply near_strict
    · intro v
      simp only [W,dgap_const]
      exact ((continuousAt_snd.sub continuousAt_const).inner (hs.dh_cont v)).abs.sub
        continuousAt_const
    · intro v _
      rw [hs.dgap,show S.dh (γ t) (W (γ t)) = 0 from hd,inner_zero_right]
      simp [W,L,he]
  filter_upwards [self_mem_nhdsWithin,h.near ht hl] with c hc hc' x hx
  have hs' := uIcc_subset_uIcc left_mem_uIcc hx
  have h' := h.mono (uIcc_subset_uIcc ht hc)
  obtain ⟨hac,hder⟩ := h'.gap_deriv (w := W) (fun _ _ => contDiffAt_const)
  have hi : |S.gap W (γ x) - S.gap W (γ t)| ≤ ε * |x-t| := by
    apply ac_abs_le (hac.mono hs')
    filter_upwards [ae_restrict_mem measurableSet_uIcc,ae_restrict_of_ae_restrict_of_subset hs' hder,
      ae_restrict_of_ae_restrict_of_subset hs' h'.eqn] with y hy h₁ h₂
    rw [h₁]
    exact (sub_neg.mp (hc' y (hs' hy) _ h₂.2.1)).le
  rw [gap_zero W hz,sub_zero] at hi
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hw)
  rw [← mul_assoc]
  exact (le_gap (w := W) (by dsimp [W]; linarith : ‖W (γ x)‖ ≤ 1 - (1-‖w‖))).trans
    ((le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left
      (subinterval_length left_mem_uIcc hx) he.le)))

theorem Arc.sublinear_unit (h : S.Arc γ u a b) (ht : t ∈ uIcc a b)
    (hz : S.h (γ t) = 0) (hs : S.Simple e (γ t)) (hw : ‖S.w e (γ t)‖ = 1)
    (ha : S.α e (γ t) = 0) (hp : 0 < δ) :
    ∀ᶠ c in 𝓝[uIcc a b] t, S.h (γ c) = 0 → ∀ x ∈ uIcc t c, S.r (γ x) ≤ δ * |c-t| := by
  let A := (‖S.H (γ t)‖^2 / δ) • S.supportRow e (γ t)
  have hl : ∀ᶠ z in 𝓝 (γ t), ∀ v, ‖v‖ ≤ 1 →
      |⟪v,S.dh z v⟫| - (δ + A (S.dh z v)) < 0 := by
    apply near_strict
    · intro v
      have hv := hs.toReady.dh_cont v
      exact (continuousAt_snd.inner hv).abs.sub
        (continuousAt_const.add (A.continuous.continuousAt.comp hv))
    · exact fun _ hv => sub_neg.mpr (hs.unit_dh hw ha hp hv)
  filter_upwards [self_mem_nhdsWithin,h.near ht hl] with c hc hc' h₀
  have h' := h.mono (uIcc_subset_uIcc ht hc)
  obtain ⟨hac,hder⟩ := h'.comp (g := A ∘ S.h) (fun x hx =>
    A.contDiff.contDiffAt.comp _ (h'.ready x hx).dh)
  refine ac_between (f := S.r ∘ γ) hp.le h'.r_ac hac (by simp [r,hz]) (by simp [r,h₀])
    (by simp [hz]) (by simp [h₀]) ?_
  filter_upwards [h'.derivs,hder,ae_restrict_mem measurableSet_uIcc] with y hd hd' hy
  rw [hd.2.2.2.deriv,hd'.deriv,← L, (h'.ready y hy).Llinear]
  exact (sub_neg.mp (hc' y hy _ hd.2.1.1)).le

theorem Arc.sublinear (h : S.Arc γ u a b) (ht : t ∈ uIcc a b)
    (hz : S.h (γ t) = 0) (hs : S.Simple e (γ t)) (hw : ‖S.w e (γ t)‖ ≤ 1)
    (ha : S.α e (γ t) = 0) (hp : 0 < δ) :
    ∀ᶠ c in 𝓝[uIcc a b] t, S.h (γ c) = 0 → ∀ x ∈ uIcc t c, S.r (γ x) ≤ δ * |c-t| := by
  rcases hw.eq_or_lt with hu|hi
  · exact h.sublinear_unit ht hz hs hu ha hp
  have hd := hs.dh_w
  rw [ha,zero_smul] at hd
  exact (h.sublinear_interior ht hz hi hd hp).mono fun _ hh _ => hh

end SwitchSystem
end Fuller
