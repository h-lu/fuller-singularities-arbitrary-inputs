module

public import Fuller.Pseudo
public import Fuller.Radial

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
open scoped RealInnerProductSpace

variable {n k : ℕ} {H : E k →L[ℝ] E k} {e : E k}

theorem alphaRate_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {X : A → Lift n k 2} {e w v : A → E k}
    (hX : ContDiff ℝ ∞ X) (he : ContDiff ℝ ∞ e) (hw : ContDiff ℝ ∞ w)
    (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun z => alphaRate (X z) (e z) (w z) (v z)) := by
  let F := fun z : A => fun Y : Lift n k 1 => drift Y - goh Y (w z)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    residual_smooth.comp (contDiff_snd.prodMk (hw.comp contDiff_fst))
  have hD := ContDiff.fderiv hF (truncate_smooth.comp hX) (by simp)
  exact he.inner ℝ (hD.clm_apply (velocity_smooth.comp (hX.prodMk hv)))

theorem test_closed {C : Set (E k)} (hc : IsCompact C) :
    IsClosed {X : Lift n k 2 | ∃ w ∈ C, goh (truncate X) w = drift (truncate X)} := by
  have ht : Continuous (fun z : Lift n k 2 × E k => truncate z.1) :=
    truncate_smooth.continuous.comp continuous_fst
  exact closed_project_compact hc
    (isClosed_eq ((goh_smooth.continuous.comp ht).clm_apply continuous_snd)
      (drift_smooth.continuous.comp ht))

def axisTest (X : Lift n k 2) (w e : E k) : Prop :=
  goh (truncate X) w = drift (truncate X) ∧ goh (truncate X) e = 0 ∧ ⟪w,e⟫ = 0 ∧
  let b := alphaRate X e w w
  let c := alphaRate X e w (w+e) - b
  endpointEquation b c (Real.sqrt (1 - ‖w‖ ^ 2))

def axisCase (n k : ℕ) : Set (Lift n k 2) :=
  {X | ∃ z ∈ Metric.closedBall (0 : E k) 1 ×ˢ Metric.sphere (0 : E k) 1, axisTest X z.1 z.2}

theorem axisCase_closed : IsClosed (axisCase n k) := by
  let A := Lift n k 2 × E k × E k
  have hX : ContDiff ℝ ∞ (fun z : A => z.1) := contDiff_fst
  have hw : ContDiff ℝ ∞ (fun z : A => z.2.1) := contDiff_snd.fst
  have he : ContDiff ℝ ∞ (fun z : A => z.2.2) := contDiff_snd.snd
  have hT := truncate_smooth.comp hX
  have hH := (goh_smooth.comp hT).continuous
  have hb := (alphaRate_smooth hX he hw hw).continuous
  have hc := (alphaRate_smooth hX he hw (hw.add he)).continuous.sub hb
  have hρ : Continuous (fun z : A => Real.sqrt (1 - ‖z.2.1‖ ^ 2)) :=
    (continuous_const.sub (hw.continuous.norm.pow 2)).sqrt
  apply closed_project_compact (R := {z : A | axisTest z.1 z.2.1 z.2.2})
    ((isCompact_closedBall (0 : E k) 1).prod (isCompact_sphere (0 : E k) 1))
  exact (isClosed_eq (hH.clm_apply hw.continuous) (drift_smooth.comp hT).continuous).inter
    ((isClosed_eq (hH.clm_apply he.continuous) continuous_const).inter
      ((isClosed_eq (hw.inner ℝ he).continuous continuous_const).inter
        (isClosed_eq ((hb.add (hρ.mul hc)).mul (hb.sub (hρ.mul hc))) continuous_const)))

theorem axisCase_iff {X : Lift n k 2} (hd : nullity (goh (truncate X)) = 1) :
    X ∈ axisCase n k ↔ ∃ w, center (truncate X) w ∧ endpoint X w := by
  constructor
  · rintro ⟨⟨w,e⟩,⟨hw,he⟩,h,hk,ho,hend⟩
    have he' : ‖e‖ = 1 := by simpa using he
    refine ⟨w,⟨h,by simpa using hw,?_⟩,e,he',hk,?_,hend⟩
    · intro z hz
      obtain ⟨c,rfl⟩ := (kernel_line_iff he' hk).mp hd z hz
      change ⟪w,e⟫ = 0 at ho
      rw [real_inner_smul_right,ho,mul_zero]
    · exact (congrArg (fun z => ⟪e,z⟫) h.symm).trans (kernel_orth (goh_skew _) hk w)
  · rintro ⟨w,hw,e,he,hk,_,hend⟩
    exact ⟨(w,e),⟨by simpa using hw.2.1,by simpa using he⟩,hw.1,hk,hw.2.2 _ hk,hend⟩

end Geometry
end Fuller
