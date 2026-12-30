module

public import Fuller.RealCoordinates
public import Fuller.Root

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

variable (X : Lift n k (r+1))

theorem data_gamma_axis (i j : Fin (k+1)) :
    (data X).gamma (axisK i) (axisK j) = bracket X i j := by
  rw [DataK.gamma_apply,data_F,cols_axis,cols_axis,data_J_axis,data_J_axis,← map_sub,data_P]
  rfl

theorem data_H (u : E k) (i : Fin k) :
    (data X).H (axisK i) (realVec u) = goh X u i := by
  rw [goh_apply]
  have he := congrArg ((data X).H (axisK i)) (expand (realVec u))
  simpa only [map_sum,map_smul,smul_eq_mul,DataK.H_apply,inc_axis,data_gamma_axis,
    realVec_apply] using he.symm

theorem data_kernel (u : E k) :
    realVec u ∈ (data X).H.ker ↔ goh X u = 0 := by
  constructor
  · intro h
    change (data X).H (realVec u) = 0 at h
    ext i
    rw [← data_H,DataK.H_skew,h]
    simp
  · intro h
    change (data X).H (realVec u) = 0
    apply ext_axes
    intro j
    rw [DataK.H_skew,data_H,h]
    simp

theorem data_nullity :
    (data X).nullity = finrank ℝ (LinearMap.ker (goh X).toLinearMap) := by
  have he : (data X).H.ker =
      Submodule.map realVec.toLinearMap (LinearMap.ker (goh X).toLinearMap) := by
    ext y
    obtain ⟨u,rfl⟩ := realVec.surjective y
    rw [data_kernel]
    constructor
    · exact fun h => ⟨u,h,rfl⟩
    · rintro ⟨z,hz,he⟩
      exact realVec.injective (show realVec z = realVec u from he) ▸
        (show goh X z = 0 from hz)
  rw [DataK.nullity,he,LinearEquiv.finrank_map_eq]

theorem aff_split (u : VecK ℝ k) : aff u = axisK 0 + inc u := by
  funext j
  cases j using Fin.cases <;> simp [axisK_apply]

theorem data_residual_coord (w : E k) (i : Fin k) :
    (data X).gamma (aff (realVec w)) (inc (axisK i)) = (drift X - goh X w) i := by
  rw [aff_split,map_add,LinearMap.add_apply,inc_axis,data_gamma_axis]
  have he := (data X).H_skew (realVec w) (axisK i)
  rw [data_H,DataK.H_apply,inc_axis] at he
  rw [he,← sub_eq_add_neg]
  rfl

theorem data_residual (w e : E k) :
    (data X).gamma (aff (realVec w)) (inc (realVec e)) = ⟪e,drift X - goh X w⟫ := by
  have he := congrArg ((data X).gamma (aff (realVec w)) ∘ inc) (expand (realVec e))
  simp only [Function.comp_apply,map_sum,map_smul,smul_eq_mul,data_residual_coord,
    realVec_apply] at he
  rw [← he,← row_realVec,row_symm,row_apply]
  rfl

theorem data_compat (w : E k) (h : goh X w = drift X) : (data X).Compat (realVec w) := by
  apply (DataK.compat_iff ..).mpr
  intro z
  obtain ⟨e,rfl⟩ := realVec.surjective z
  rw [data_residual,h,sub_self,inner_zero_right]

end Fuller.Algebraic
