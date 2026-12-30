module

public import Fuller.Feedback
public import Fuller.Regularity
public import Fuller.Layers
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}
variable {s b t : ℝ} {a : M}

theorem local_time_box (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {S : Set ℝ} (hS : S ∈ 𝓝[Icc 0 T] t) :
    ∃ s b, 0 ≤ s ∧ s < b ∧ b ≤ T ∧ Icc s b ∈ 𝓝[Icc 0 T] t ∧ Icc s b ⊆ S := by
  obtain ⟨o, ho, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hS
  obtain ⟨l, r, ⟨hl, hr⟩, ho'⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨u, hlu, hut⟩ := exists_between hl
  obtain ⟨v, htv, hvr⟩ := exists_between hr
  refine ⟨max 0 u, min T v, le_max_left .., ?_, min_le_left .., ?_, ?_⟩
  · exact max_lt (lt_min hT (ht.1.trans_lt htv))
      (lt_min (hut.trans_le ht.2) (hut.trans htv))
  · exact mem_nhdsWithin.mpr ⟨Ioo u v, isOpen_Ioo, ⟨hut, htv⟩, fun x hx =>
      ⟨max_le hx.2.1 hx.1.1.le, le_min hx.2.2 hx.1.2.le⟩⟩
  · intro x hx
    obtain ⟨⟨h₀,hu⟩,hT',hv⟩ := (show (0 ≤ x ∧ u ≤ x) ∧ x ≤ T ∧ x ≤ v from
      ⟨max_le_iff.mp hx.1, le_min_iff.mp hx.2⟩)
    exact hsub ⟨ho' ⟨hlu.trans_le hu, hv.trans_lt hvr⟩, h₀, hT'⟩

omit [IsManifold 𝓘(ℝ, E n) ∞ M] in
theorem ChartInterval.subset (hc : ChartInterval (n := n) T q a s b) :
    Icc s b ⊆ Icc 0 T := Icc_subset_Icc hc.1 hc.2.2.1

theorem Associated.chartInterval (hu : Associated f T q u) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (ha : q t ∈ (chartAt (E n) a).source) :
    ∃ s b, ChartInterval (n := n) T q a s b ∧ s < b ∧ Icc s b ∈ 𝓝[Icc 0 T] t := by
  obtain ⟨s,b,hs,hb,hbT,hn,hi⟩ := local_time_box hT ht
    ((hu.2.1 t ht).preimage_mem_nhdsWithin ((chartAt (E n) a).open_source.mem_nhds ha))
  exact ⟨s,b,⟨hs,hb.le,hbT,hi⟩,hb,hn⟩

theorem Extremal.phase_continuous (he : Extremal f T q p u)
    (hc : ChartInterval (n := n) T q a s b) : ContinuousOn (phase a p) (Icc s b) := by
  rw [← uIcc_of_le hc.2.1]
  exact (he.2.2.1 a s b hc).continuousOn

theorem Extremal.phase_continuousWithinAt (he : Extremal f T q p u) (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (ha : q t ∈ (chartAt (E n) a).source) :
    ContinuousWithinAt (phase a p) (Icc 0 T) t := by
  obtain ⟨s,b,hc,_,hn⟩ := he.1.chartInterval hT ht ha
  exact (he.phase_continuous hc t (mem_of_mem_nhdsWithin ht hn)).mono_of_mem_nhdsWithin hn

theorem Extremal.phase_derivative (he : Extremal f T q p u)
    (hc : ChartInterval (n := n) T q a s b) :
    ∀ᵐ x ∂volume.restrict (Icc s b),
      HasDerivWithinAt (phase a p) (flowRhs f a (u x) (phase a p x)) (Icc s b) x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hc.subset he.1.2.2.2,
    ae_restrict_of_ae_restrict_of_subset hc.subset he.2.2.2] with x hx hq hp
  exact ((hq a (hc.2.2.2 hx)).prodMk (hp.1 a (hc.2.2.2 hx))).mono hc.subset

theorem Extremal.feedback_ae (he : Extremal f T q p u)
    (hc : ChartInterval (n := n) T q a s b)
    (hr : MapsTo (phase a p) (Icc s b) (regularRegion f a)) :
    u =ᵐ[volume.restrict (Icc s b)] feedback f a ∘ phase a p := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset hc.subset he.1.1.2,
    ae_restrict_of_ae_restrict_of_subset hc.subset he.2.2.2] with x hx hu hm
  exact maximizer_eq (hc.2.2.2 hx) (hr hx).2 hu hm.2

theorem Extremal.smooth_of_regular (he : Extremal f T q p u)
    (hc : ChartInterval (n := n) T q a s b) (hsb : s < b)
    (hr : MapsTo (phase a p) (Icc s b) (regularRegion f a)) :
    ContDiffOn ℝ ∞ (phase a p) (Icc s b) := by
  refine ac_smooth_ode hsb (he.2.2.1 a s b hc) (contDiffOn_closedLoop f a) hr ?_
  filter_upwards [he.phase_derivative hc, he.feedback_ae hc hr] with x hx heq
  rw [heq] at hx
  exact hx

/-- Every exceptional control time, including a possible endpoint, is a
switching zero. No independence assumption on the tuple is used. -/
theorem Extremal.sigmaU_subset_switchingZeros (he : Extremal f T q p u) (hT : 0 < T) :
    sigmaU T u ⊆ switchingZeros f T p := by
  rintro t ⟨ht, hsing⟩
  refine ⟨ht, fun i => ?_⟩
  by_contra hi
  apply hsing
  let a := q t
  have ha : q t ∈ (chartAt (E n) a).source := mem_chart_source _ _
  have hreg : phase a p t ∈ regularRegion f a := by
    refine ⟨(chartAt (E n) a).map_source ha, fun hh => hi ?_⟩
    rw [← switching_apply f p ha, hh]
    rfl
  have hR := (he.phase_continuousWithinAt hT ht ha).preimage_mem_nhdsWithin
    ((regularRegion_open f a).mem_nhds hreg)
  have hC := (he.1.2.1 t ht).preimage_mem_nhdsWithin ((chartAt (E n) a).open_source.mem_nhds ha)
  obtain ⟨s,b,hs,hb,hbT,hn,hi⟩ := local_time_box hT ht (inter_mem hC hR)
  have hc : ChartInterval (n := n) T q a s b := ⟨hs, hb.le, hbT, fun _ hx => (hi hx).1⟩
  have hr : MapsTo (phase a p) (Icc s b) (regularRegion f a) := fun _ hx => (hi hx).2
  obtain ⟨o,ho,hto,hsub⟩ := mem_nhdsWithin.mp hn
  refine ⟨o,feedback f a ∘ phase a p,ho,hto,?_,?_,?_⟩
  · exact ((contDiffOn_feedback f a).comp (he.smooth_of_regular hc hb hr) hr).mono hsub
  · exact fun x hx => (NormedSpace.norm_normalize (hr (hsub hx)).2).le
  · exact ae_restrict_of_ae_restrict_of_subset hsub (he.feedback_ae hc hr)

end Fuller
