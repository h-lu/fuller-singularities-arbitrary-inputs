module

public import Fuller.Prolong

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
open scoped RealInnerProductSpace

variable {n k r : ℕ}

theorem switching_smooth : ContDiff ℝ ∞ (switching : Lift n k r → E k) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  change ContDiff ℝ ∞ (fun X : Lift n k r => X.2 (X.1.2 i.succ emptyIdx))
  fun_prop

theorem bracket_smooth (i j : Fin (k+1)) :
    ContDiff ℝ ∞ (fun X : Lift n k (r+1) => bracket X i j) := by
  unfold bracket jac value
  fun_prop

theorem drift_smooth : ContDiff ℝ ∞ (drift : Lift n k (r+1) → E k) :=
  (contDiff_piLp 2).mpr fun i => bracket_smooth _ i.succ

theorem goh_smooth : ContDiff ℝ ∞ (goh : Lift n k (r+1) → E k →L[ℝ] E k) := by
  apply ContDiff.sum
  intro j _
  exact ContDiff.smulRight contDiff_const ((contDiff_piLp 2).mpr fun i => bracket_smooth i.succ j.succ)

theorem bracket_flip (X : Lift n k (r+1)) (i j : Fin (k+1)) :
    bracket X i j = -bracket X j i := by
  simp [bracket]

theorem goh_apply (X : Lift n k (r+1)) (v : E k) (i : Fin k) :
    goh X v i = ∑ j : Fin k, v j * bracket X i.succ j.succ := by
  change (EuclideanSpace.proj i) (goh X v) = _
  simp [goh,sum_apply,map_sum]

def Skew (H : E k →L[ℝ] E k) : Prop := ∀ u v : E k, ⟪u,H v⟫ = -⟪v,H u⟫

theorem goh_skew (X : Lift n k (r+1)) : Skew (goh X) := by
  intro u v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, goh_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [bracket_flip]
  ring

theorem Skew.self {H : E k →L[ℝ] E k} (h : Skew H) (v : E k) : ⟪v,H v⟫ = 0 := by
  linarith [h v v]

theorem switching_scale (X : Lift n k r) (c : ℝ) :
    switching (scale c X) = c • switching X := rfl

theorem drift_scale (X : Lift n k (r+1)) (c : ℝ) :
    drift (scale c X) = c • drift X := rfl

theorem goh_scale (X : Lift n k (r+1)) (c : ℝ) :
    goh (scale c X) = c • goh X := by
  apply ContinuousLinearMap.ext
  intro v
  ext i
  simp only [goh_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change v j * (c * bracket X i.succ j.succ) = c * (v j * bracket X i.succ j.succ)
  ring

/-- The linearized kernel residual is smooth in the second jet and all
three fixed arguments, even without a rank restriction. -/
theorem residual_smooth : ContDiff ℝ ∞
    (fun z : Lift n k 1 × E k => drift z.1 - goh z.1 z.2) :=
  (drift_smooth.comp contDiff_fst).sub ((goh_smooth.comp contDiff_fst).clm_apply contDiff_snd)

theorem residual_fixed (w : E k) : ContDiff ℝ ∞
    (fun X : Lift n k 1 => drift X - goh X w) :=
  drift_smooth.sub (goh_smooth.clm_apply contDiff_const)

theorem alphaRate_scale (X : Lift n k 2) (c : ℝ) (e w v : E k) :
    alphaRate (scale c X) e w v = c * alphaRate X e w v := by
  let F := fun Y : Lift n k 1 => drift Y - goh Y w
  have h : F ∘ scale c = c • F := by
    ext Y : 1
    simp only [Function.comp_apply, F, drift_scale,goh_scale,smul_apply,Pi.smul_apply,smul_sub]
  have hD : Differentiable ℝ F := (residual_fixed w).differentiable (by simp)
  have hd := congrArg (fun g => fderiv ℝ g (truncate X)) h
  rw [fderiv_comp _ (hD _) ((scale c).differentiable _),
      (scale c).fderiv] at hd
  rw [fderiv_const_smul (hD _)] at hd
  unfold alphaRate
  rw [truncate_scale,total_scale]
  change ⟪e, (fderiv ℝ F (scale c (truncate X))).comp (scale c) (total X v)⟫ = _
  rw [hd, smul_apply,real_inner_smul_right]
  
end Geometry
end Fuller
