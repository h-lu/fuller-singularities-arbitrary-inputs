module

public import Fuller.Energy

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

variable {σ τ : ℝ}

def adjustment (S : SwitchSystem X k) (e : X → E k) (σ : ℝ) (z : X) : E k →L[ℝ] ℝ :=
  (σ * S.y e z / S.ρ e z) • S.supportRow e z

def compensated (S : SwitchSystem X k) (e : X → E k) (σ : ℝ) (z : X) : ℝ :=
  S.gap (S.tip e σ) z - S.adjustment e σ z (S.h z)

def dcompensated (S : SwitchSystem X k) (e : X → E k) (σ : ℝ) (z : X) (v : E k) : ℝ :=
  S.dgap (S.tip e σ) z v -
    S.L (fun y => S.adjustment e σ y (S.h y)) z v

def edgeRow (S : SwitchSystem X k) (e : X → E k) (σ : ℝ) (z : X) (v : E k) : E k →L[ℝ] ℝ :=
  (σ * S.ρ e z - ν e z v) • S.correction e z - dual (S.L (S.tip e σ) z v) -
    S.L (S.adjustment e σ) z v

theorem Interior.dadjust (h : S.Interior e z) (σ : ℝ) :
    ContDiffAt ℝ ∞ (S.adjustment e σ) z := by
  have hs : ContDiffAt ℝ ∞ (S.supportRow e) z :=
    (dual.contDiff.contDiffAt.comp z h.dw).clm_comp h.dJ
  exact ((contDiffAt_const.mul h.dy).div h.dρ h.rp.ne').smul hs

theorem Interior.edgeRow_cont (h : S.Interior e z) (σ : ℝ) (v : E k) :
    ContinuousAt (Function.uncurry (S.edgeRow e σ)) (z,v) := by
  have ha := h.toReady.L_smooth (h.dtip σ) v
  have hb := h.toReady.L_smooth (h.dadjust σ) v
  have hc : ContinuousAt (fun p : X × E k => ν e p.1 p.2) (z,v) :=
    (h.de.continuousAt.comp continuousAt_fst).inner continuousAt_snd
  change ContinuousAt (fun p : X × E k => S.edgeRow e σ p.1 p.2) (z,v)
  unfold edgeRow
  refine ContinuousAt.sub (ContinuousAt.sub ?_ ?_) hb.continuousAt
  · have hd : ContinuousAt (fun p : X × E k => σ * S.ρ e p.1) (z,v) :=
      ((continuousAt_const (y := σ)).mul h.dρ.continuousAt).tendsto.comp
        (continuousAt_fst (p := (z,v)))
    exact (hd.sub hc).smul (h.dcorrection.continuousAt.tendsto.comp (continuousAt_fst (p := (z,v))))
  · exact dual.continuous.continuousAt.tendsto.comp ha.continuousAt

theorem adjustment_zero (hy : S.y e z = 0) (σ : ℝ) : S.adjustment e σ z = 0 := by
  simp [adjustment,hy]

theorem Interior.edge_rate (h : S.Interior e z) (σ : ℝ) (v : E k) :
    S.dcompensated e σ z v =
      S.y e z * (ν e z v - σ * S.ρ e z) -
      (σ * S.y e z / S.ρ e z) * S.supportRow e z (S.dh z v) +
      S.edgeRow e σ z v (S.h z) := by
  rw [dcompensated,h.dgap_along (l := σ * S.ρ e z) rfl,L_apply S v (h.dadjust σ) h.dh,
    show S.L S.h z v = _ from h.rate v]
  simp only [edgeRow,sub_apply,smul_apply,smul_eq_mul]
  have hd (u v : E k) : dual u v = ⟪u,v⟫ := rfl
  have had : S.adjustment e σ z (S.dh z v) =
      (σ * S.y e z / S.ρ e z) * S.supportRow e z (S.dh z v) := rfl
  rw [hd,had,y]
  ring

theorem Interior.edge_upper (h : S.Interior e z) (hσ : |σ| = 1) (hτ : |τ| = 1)
    (hs : 0 ≤ τ * σ * S.y e z) (hv : ‖v‖ ≤ 1) :
    τ * S.dcompensated e σ z v ≤ ‖S.edgeRow e σ z v‖ * S.r z := by
  have hi := mul_le_mul_of_nonneg_left (h.support hσ hv) hs
  have h₁ : τ * S.edgeRow e σ z v (S.h z) ≤ ‖S.edgeRow e σ z v‖ * S.r z := by
    apply (le_abs_self _).trans
    rw [abs_mul,hτ,one_mul]
    exact (S.edgeRow e σ z v).le_opNorm _
  have hh : σ ^ 2 = 1 := by rw [← sq_abs,hσ,one_pow]
  rw [h.edge_rate]
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi,h₁,congrArg (fun c => c * τ * S.y e z * ν e z v) hh]

theorem Arc.edge_deriv (h : S.Arc γ u a b) (hi : ∀ x ∈ uIcc a b, S.Interior e (γ x))
    (σ : ℝ) :
    AbsolutelyContinuousOnInterval (S.compensated e σ ∘ γ) a b ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b),
      deriv (S.compensated e σ ∘ γ) x = S.dcompensated e σ (γ x) (u x) := by
  obtain ⟨hg,hg'⟩ := h.gap_deriv (fun x hx => (hi x hx).dtip σ)
  obtain ⟨hp,hp'⟩ := h.comp (g := fun y => S.adjustment e σ y (S.h y))
    (fun x hx => ((hi x hx).dadjust σ).clm_apply (hi x hx).dh)
  refine ⟨hg.sub hp,?_⟩
  filter_upwards [ae_diff hg,hg',hp'] with x hx he hd
  rw [dcompensated,← he]
  exact (hx.hasDerivAt.sub hd).deriv

end SwitchSystem
end Fuller
