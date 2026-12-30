module

public import Fuller.Singular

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

def potential (S : SwitchSystem X k) (e : X → E k) (z : X) : ℝ :=
  S.weight e z * (S.y e z * S.y e z)

def energy (S : SwitchSystem X k) (e : X → E k) (z : X) : ℝ :=
  S.gap (S.singular e) z - S.potential e z

def denergy (S : SwitchSystem X k) (e : X → E k) (z : X) (v : E k) : ℝ :=
  S.dgap (S.singular e) z v - S.L (S.potential e) z v

def dual : E k →L[ℝ] E k →L[ℝ] ℝ := innerSL ℝ

/-- Coefficient of the term linear in h in the energy derivative. -/
def energyRow (S : SwitchSystem X k) (e : X → E k) (z : X) (v : E k) : E k →L[ℝ] ℝ :=
  (S.root e z - ν e z v) • S.correction e z - dual (S.L (S.singular e) z v) -
    (2 * S.weight e z * S.y e z) • (S.L (S.correction e) z v)

theorem Interior.dpotential (h : S.Interior e z) : ContDiffAt ℝ ∞ (S.potential e) z :=
  h.dweight.mul (h.dy.mul h.dy)

theorem Interior.energyRow_cont (h : S.Interior e z) (v : E k) :
    ContinuousAt (Function.uncurry (S.energyRow e)) (z,v) := by
  have ha := h.toReady.L_smooth h.dsingular v
  have hb := h.toReady.L_smooth h.dcorrection v
  have hc : ContinuousAt (fun p : X × E k => ν e p.1 p.2) (z,v) :=
    (h.de.continuousAt.comp continuousAt_fst).inner continuousAt_snd
  change ContinuousAt (fun p : X × E k => S.energyRow e p.1 p.2) (z,v)
  unfold energyRow
  refine ContinuousAt.sub (ContinuousAt.sub ?_ ?_) ?_
  · exact ((h.droot.continuousAt.comp continuousAt_fst).sub hc).smul
      (h.dcorrection.continuousAt.comp continuousAt_fst)
  · exact dual.continuous.continuousAt.tendsto.comp ha.continuousAt
  · have hd : ContinuousAt (fun p : X × E k => 2 * S.weight e p.1 * S.y e p.1) (z,v) :=
      ((continuousAt_const (y := (2:ℝ))).mul h.dweight.continuousAt).mul h.dy.continuousAt
        |>.tendsto.comp (continuousAt_fst (p := (z,v)))
    exact hd.smul hb.continuousAt

theorem energy_zero (hh : S.h z = 0) (hy : S.y e z = 0) : S.energy e z = 0 := by
  simp [energy,potential,gap_zero _ hh,hy]

theorem Interior.identity (h : S.Interior e z) (v : E k) :
    2 * S.weight e z * (S.bRate e z + ν e z v * S.cRate e z) =
      ν e z v - S.root e z := by
  rw [show S.bRate e z = -(S.root e z * S.cRate e z) from eq_neg_of_add_eq_zero_left h.root_eq]
  linear_combination (ν e z v - S.root e z) * h.weight_eq

theorem Interior.energy_rate (h : S.Interior e z) (v : E k) :
    S.denergy e z v =
      S.energyRow e z v (S.h z) - S.L (S.weight e) z v * S.y e z ^ 2 := by
  rw [denergy,h.dgap_along (l := S.root e z) rfl]
  unfold potential
  rw [L_mul S v h.dweight (h.dy.mul h.dy),L_mul S v h.dy h.dy,h.Ly]
  simp only [energyRow,sub_apply,smul_apply,smul_eq_mul]
  have hd (u v : E k) : dual u v = ⟪u,v⟫ := rfl
  rw [hd]
  have hα : S.α e z = S.y e z - S.correction e z (S.h z) := by rw [y,add_sub_cancel_right]
  rw [hα]
  linear_combination -(S.y e z) * h.identity v

theorem Arc.energy_deriv (h : S.Arc γ u a b) (hi : ∀ x ∈ uIcc a b, S.Interior e (γ x)) :
    AbsolutelyContinuousOnInterval (S.energy e ∘ γ) a b ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b), deriv (S.energy e ∘ γ) x = S.denergy e (γ x) (u x) := by
  obtain ⟨hg,hg'⟩ := h.gap_deriv (fun x hx => (hi x hx).dsingular)
  obtain ⟨hp,hp'⟩ := h.comp (fun x hx => (hi x hx).dpotential)
  refine ⟨hg.sub hp,?_⟩
  filter_upwards [ae_diff hg,hg',hp'] with x hx he hd
  rw [denergy,← he]
  exact (hx.hasDerivAt.sub hd).deriv

end SwitchSystem
end Fuller
