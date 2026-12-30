module

public import Fuller.RealRate

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

theorem data_switch {X : Lift n k r} (h : Geometry.switching X = 0) : (data X).Switching := by
  have he : ∀ i : Fin k, X.2 (value X.1.2 i.succ) = 0 := fun i =>
    congrArg (fun v : E k => v i) h
  intro z
  rw [← DataK.F_inc,data_F,cols_inc,map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul,data_P,he,smul_zero]

theorem data_center {X : Lift n k 2} {w : E k} (hw : center (truncate X) w) :
    (data X).Center (realVec w) := by
  refine ⟨?_,fun z hz => ?_⟩
  · have hc := data_compat (truncate X) w hw.1
    rw [DataK.Compat,truncate_gamma] at hc
    exact hc
  · obtain ⟨y,rfl⟩ := realVec.surjective z
    rw [← truncate_H X,data_kernel] at hz
    rw [row_realVec]
    exact hw.2.2 _ hz

theorem real_sphere {e : E k} (he : ‖e‖ = 1) : OnSphere (realVec e) := by
  rw [OnSphere,row_realVec,real_inner_self_eq_norm_sq,he,one_pow]

theorem root_sphere {X : Lift n k 1} {w e : E k} (hw : center X w)
    (he : ‖e‖ = 1) (hk : goh X e = 0) {t : ℝ} (ht : t^2 = 1 - ‖w‖^2) :
    OnSphere (realVec w + t • realVec e) := by
  rw [← map_smul,← map_add,OnSphere,row_realVec,inner_add_left,inner_add_right,
    inner_add_right,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm w e,hw.2.2 e hk,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,he]
  nlinarith

theorem data_root {X : Lift n k 2} {w : E k} (hw : center (truncate X) w)
    (hd : (data X).nullity = 1) (h : endpoint X w) :
    ∃ e u, (data X).Root (realVec w) e u := by
  obtain ⟨e,he,hk,_,hr⟩ := h
  let ρ := Real.sqrt (1 - ‖w‖ ^ 2)
  let b := alphaRate X e w w
  let c := alphaRate X e w (w+e) - b
  change (b + ρ * c) * (b - ρ * c) = 0 at hr
  have hr' : ρ^2 = 1 - ‖w‖^2 :=
    Real.sq_sqrt (by nlinarith [hw.2.1,norm_nonneg w])
  obtain ⟨t,ht,ht'⟩ : ∃ t : ℝ, t^2 = 1 - ‖w‖^2 ∧ b + t * c = 0 := by
    rcases mul_eq_zero.mp hr with h₁|h₂
    · exact ⟨ρ,hr',h₁⟩
    · exact ⟨-ρ,by rw [neg_sq,hr'],by rw [neg_mul,← sub_eq_add_neg,h₂]⟩
  refine ⟨realVec e,realVec w + t • realVec e,hd,real_sphere he,?_,data_center hw,
    ⟨t,rfl⟩,root_sphere hw he hk ht,?_⟩
  · rw [← truncate_H X,data_kernel]
    exact hk
  · rw [DataK.rate_shift,← map_add,data_rate,data_rate]
    exact ht'

theorem data_start {X : Lift n k 2} (hx : X ∈ initial false) :
    ∃ w, (data X).Start w := by
  obtain ⟨hp,hs,w,hw,h₀,h₁⟩ := hx
  have hd : (data X).nullity = finrank ℝ (LinearMap.ker (goh (truncate X)).toLinearMap) := by
    rw [← data_nullity,DataK.nullity,DataK.nullity,truncate_H]
  refine ⟨realVec w,?_,data_switch hs,data_center hw,
    fun h => real_sphere (h₀ (hd.symm.trans h)),fun h => data_root hw h (h₁ (hd.symm.trans h))⟩
  exact fun he => hp.1 (realCov.map_eq_zero_iff.mp (row_eq_zero.mp he))

end Fuller.Algebraic
