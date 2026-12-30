module

public import Fuller.SwitchSystem
public import Mathlib.Topology.Order.Separable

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

theorem ae_level {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : ℝ → Y)
    (c : Y) : ∀ᵐ x ∂volume, g x = c → ∀ w, HasDerivAt g w x → w = 0 := by
  let A := {x | g x = c}
  have hn := (countable_ofPred_isolated_within (s := A)).measure_zero (volume : Measure ℝ)
  have ha : ∀ᵐ x ∂volume, ¬(x ∈ A ∧ 𝓝[A \ {x}] x = ⊥) := ae_iff.mpr (by simpa using hn)
  filter_upwards [ha] with x hx he w hd
  have h : (𝓝[A \ {x}] x).NeBot := ⟨fun hh => hx ⟨he,hh⟩⟩
  apply direction_zero (ℒ := 𝓝[A \ {x}] x) le_rfl
    (hd.hasDerivAtFilter (Filter.prod_mono nhdsWithin_le_nhds le_rfl))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Eq.trans (show g z = c from hz.1) he.symm

theorem Arc.zero_rate (h : S.Arc γ u a b) (hz : ∀ x ∈ uIcc a b, S.h (γ x) = 0) :
    ∀ᵐ x ∂volume.restrict (uIcc a b), S.dh (γ x) (u x) = 0 := by
  filter_upwards [h.derivs,ae_restrict_mem measurableSet_uIcc,
    ae_restrict_of_ae (ae_level (S.h ∘ γ) 0)] with x hd hx hl
  exact hl (hz x hx) _ hd.2.2.1

theorem Arc.comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y}
    (h : S.Arc γ u a b) (hg : ∀ x ∈ uIcc a b, ContDiffAt ℝ ∞ g (γ x)) :
    AbsolutelyContinuousOnInterval (g ∘ γ) a b ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b),
      HasDerivAt (g ∘ γ) (fderiv ℝ g (γ x) (S.V (γ x) (u x))) x := by
  refine ⟨ac_comp h.ac hg,?_⟩
  filter_upwards [h.eqn,ae_restrict_mem measurableSet_uIcc] with x hd hx
  exact ((hg x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hd.1

variable [CompleteSpace X]

theorem Arc.smooth {w : X → E k} (h : S.Arc γ u a b)
    (hw : ∀ x ∈ uIcc a b, ContDiffAt ℝ ∞ w (γ x) ∧ ‖w (γ x)‖ ≤ 1)
    (he : u =ᵐ[volume.restrict (uIcc a b)] w ∘ γ) {T : ℝ}
    (ht : uIcc a b ∈ 𝓝 t) : SmoothNear T u t := by
  obtain ⟨hl,hr⟩ := Icc_mem_nhds_iff.mp ht
  let D := γ '' (uIcc a b)
  have hm : MapsTo γ (uIcc a b) D := mapsTo_image ..
  have hv : ContDiffOn ℝ ∞ (fun y => S.V y (w y)) D := by
    rintro _ ⟨x,hx,rfl⟩
    exact ((h.ready x hx).loop (hw x hx).1).contDiffWithinAt
  have hw' : ContDiffOn ℝ ∞ w D := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hw x hx).1.contDiffWithinAt
  have hγ : ContDiffOn ℝ ∞ γ (uIcc a b) := by
    refine ac_smooth_ode (hl.trans hr) (h.ac.mono (by rw [uIcc_of_le (hl.trans hr).le]; exact Subset.rfl)) hv hm ?_
    filter_upwards [h.eqn,he] with x hd hx
    rw [← show u x = w (γ x) from hx]
    exact hd.1.hasDerivWithinAt
  obtain ⟨o,ho,ht',hs⟩ := mem_nhds_iff.mp ht
  have sub : o ∩ Icc 0 T ⊆ uIcc a b := inter_subset_left.trans ho
  exact ⟨o, w ∘ γ, ht',hs,((hw'.comp hγ hm).mono sub),fun x hx => (hw x (sub hx)).2,
    ae_restrict_of_ae_restrict_of_subset sub he⟩

/-- At an interior nonzero point the smooth feedback gives the differential
equation at that point. This permits evaluating the rate at an interior peak. -/
theorem Arc.off_zero (h : S.Arc γ u a b) (ht : uIcc a b ∈ 𝓝 t) (hn : S.h (γ t) ≠ 0) :
    HasDerivAt γ (S.V (γ t) (NormedSpace.normalize (S.h (γ t)))) t := by
  have hh := (h.h_ac.continuousOn t (mem_of_mem_nhds ht)).continuousAt ht
  have hr : ∀ᶠ x in 𝓝 t, S.h (γ x) ≠ 0 := hh.eventually_ne hn
  obtain ⟨l,r,⟨hl,hr'⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem ht hr)
  obtain ⟨c,hc,hct⟩ := exists_between hl
  obtain ⟨d,htd,hd⟩ := exists_between hr'
  have hi (x) (hx : x ∈ Icc c d) : x ∈ uIcc a b ∧ S.h (γ x) ≠ 0 :=
    hsub ⟨hc.trans_le hx.1,hx.2.trans_lt hd⟩
  have hac := h.mono (c := c) (d := d) (by
    rw [uIcc_of_le (hct.trans htd).le]; exact fun x hx => (hi x hx).1)
  let g := fun x => S.V (γ x) (NormedSpace.normalize (S.h (γ x)))
  have hg : ContinuousOn g (Icc c d) := by
    intro x hx
    have hγ := (h.ac.continuousOn x (hi x hx).1).mono (fun y hy => (hi y hy).1)
    have h' := (h.h_ac.continuousOn x (hi x hx).1).mono (fun y hy => (hi y hy).1)
    have hc' : ContinuousWithinAt (fun y => NormedSpace.normalize (S.h (γ y))) (Icc c d) x :=
      (h'.norm.inv₀ (norm_ne_zero_iff.mpr (hi x hx).2)).smul h'
    exact ((h.ready x (hi x hx).1).flow (NormedSpace.normalize (S.h (γ x)))).continuousAt.tendsto.comp
      (hγ.prodMk_nhds hc')
  have he : ∀ᵐ x ∂volume.restrict (Icc c d), HasDerivWithinAt γ (g x) (Icc c d) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (show Icc c d ⊆ uIcc a b from fun x hx => (hi x hx).1)
        h.eqn] with x hx hdx
    unfold g
    rw [← hdx.2.eq (hi x hx).2]
    exact hdx.1.hasDerivWithinAt
  exact (ac_derivative (hct.trans htd).le hac.ac hg he _ ⟨hct.le,htd.le⟩).hasDerivAt
    (Icc_mem_nhds hct htd)

end SwitchSystem
end Fuller
