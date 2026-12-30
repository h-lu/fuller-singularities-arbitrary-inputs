module

public import Fuller.ChartSystem
public import Fuller.Invertible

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

theorem inside_return {D : Set ℝ} (ha : AccPt t (𝓟 D)) {P : ℝ → Prop}
    (hp : ∀ᶠ c in 𝓝[D \ {t}] t, P c) :
    ∃ c, P c ∧ ∃ x ∈ D, uIcc t c ∈ 𝓝 x := by
  have he : D = (D ∩ Iic t) ∪ (D ∩ Ici t) := by
    ext y
    simp only [mem_union,mem_inter_iff,mem_Iic,mem_Ici]
    have := le_total y t
    tauto
  rw [he,← sup_principal,accPt_sup] at ha
  have hs {A : Set ℝ} (ha : AccPt t (𝓟 (D ∩ A))) :
      ∃ c ∈ A, c ≠ t ∧ P c := by
    have hh := accPt_principal_iff_nhdsWithin.mp ha
    have hle := nhdsWithin_mono t (sdiff_subset_sdiff_left (inter_subset_left (s := D) (t := A))
      (t := {t}))
    obtain ⟨c,hc,hc'⟩ := ((hp.filter_mono hle).and self_mem_nhdsWithin).exists
    exact ⟨c,hc'.1.2,hc'.2,hc⟩
  rcases ha with ha|ha
  · obtain ⟨c,hc,hne,hP⟩ := hs ha
    have hct := lt_of_le_of_ne (show c ≤ t from hc) hne
    have hh := accPt_principal_iff_nhdsWithin.mp ha
    obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x in 𝓝[(D ∩ Iic t) \ {t}] t, c < x from
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hct)).and self_mem_nhdsWithin).exists
    exact ⟨c,hP,x,hx'.1.1,by rw [uIcc_of_ge hct.le]; exact Icc_mem_nhds hx (lt_of_le_of_ne hx'.1.2 hx'.2)⟩
  · obtain ⟨c,hc,hne,hP⟩ := hs ha
    have htc := lt_of_le_of_ne (show t ≤ c from hc) hne.symm
    have hh := accPt_principal_iff_nhdsWithin.mp ha
    obtain ⟨x,hx,hx'⟩ := ((show ∀ᶠ x in 𝓝[(D ∩ Ici t) \ {t}] t, x < c from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htc)).and self_mem_nhdsWithin).exists
    exact ⟨c,hP,x,hx'.1.1,by rw [uIcc_of_le htc.le]; exact Icc_mem_nhds (lt_of_le_of_ne hx'.1.2 (Ne.symm hx'.2)) hx⟩

theorem no_regular_returns {T : ℝ} (ht : t ∈ derived (sigmaU T u) 1)
    (hn : uIcc a b ∈ 𝓝[Icc 0 T] t)
    (hz : ∀ c ∈ uIcc a b, c ∈ sigmaU T u → S.h (γ c) = 0)
    (hp : ∀ᶠ c in 𝓝[uIcc a b] t, S.h (γ c) = 0 → ∀ x, uIcc t c ∈ 𝓝 x → SmoothNear T u x) :
    False := by
  have hle : 𝓝[sigmaU T u \ {t}] t ≤ 𝓝[Icc 0 T] t :=
    nhdsWithin_mono t (sdiff_subset.trans (fun _ hx => hx.1))
  have hle' : 𝓝[sigmaU T u \ {t}] t ≤ 𝓝[uIcc a b] t :=
    le_inf (hle.trans nhdsWithin_le_nhds) (le_principal_iff.mpr (hle hn))
  obtain ⟨c,hc,x,hx,hx'⟩ := inside_return ht.1
    (((hp.filter_mono hle').and (hle' self_mem_nhdsWithin)).and self_mem_nhdsWithin)
  exact hx.2 (hc.1.1 (hz c hc.1.2 hc.2.1) x hx')

end SwitchSystem

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}
variable {a : M} {t : ℝ}
open Geometry

theorem Extremal.return_box (he : Extremal f T q p u) (hT : 0 < T)
    (ht : t ∈ derived (sigmaU T u) 1) (ha : q t ∈ (chartAt (E n) a).source) :
    ∃ s b, (chartSystem f a).Arc (phase a p) u s b ∧ uIcc s b ∈ 𝓝[Icc 0 T] t ∧
      t ∈ uIcc s b ∧ ∀ c ∈ uIcc s b, c ∈ sigmaU T u → (chartSystem f a).h (phase a p c) = 0 := by
  obtain ⟨s,b,hc,hsb,hn⟩ := he.1.chartInterval hT ht.2.1 ha
  refine ⟨s,b,he.arc hc,?_⟩
  rw [uIcc_of_le hsb.le]
  refine ⟨hn,mem_of_mem_nhdsWithin ht.2.1 hn,fun c hc' hs => ?_⟩
  ext i
  exact (switching_apply f p (hc.2.2.2 hc') i).trans ((he.sigmaU_subset_switchingZeros hT hs).2 i)

theorem Extremal.return_unit (he : Extremal f T q p u) (hT : 0 < T)
    (ht : t ∈ derived (sigmaU T u) 1) (ha : q t ∈ (chartAt (E n) a).source)
    {w : E k} (hw : center (liftedJet 1 f a p t) w)
    (hd : nullity (goh (liftedJet 1 f a p t)) = 0) : ‖w‖ = 1 := by
  obtain ⟨s,b,h,hn,ht',hz⟩ := he.return_box hT ht ha
  have hi : ((chartSystem f a).H (phase a p t)).IsInvertible := invertible_iff_nullity.mpr hd
  have hv : (chartSystem f a).invControl (phase a p t) = w := by
    apply hi.injective
    rw [SwitchSystem.invControl,hi.self_apply_inverse]
    exact hw.1.symm
  refine hw.2.1.eq_or_lt.resolve_right fun hw' => ?_
  have hr := h.inv_regular ht' (hz _ ht' ht.2) hi (hv.symm ▸ hw') T
  apply SwitchSystem.no_regular_returns ht hn hz
  exact hr.mono fun _ h' _ => h'

end Fuller
