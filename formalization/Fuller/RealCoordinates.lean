module

public import Fuller.Kinematics
public import Fuller.Mixed
public import Fuller.Brackets

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

def realVec : E n ≃ₗ[ℝ] VecK ℝ n where
  toFun x := x.ofLp
  invFun x := WithLp.toLp 2 x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realVec_apply (x : E n) (i) : realVec x i = x i := rfl

@[simp] theorem realVec_axis (i : Fin n) : realVec (axis i) = axisK i := by
  funext j
  simp [realVec_apply,axis,axisK_apply]

theorem row_realVec (x y : E n) : row (realVec x) (realVec y) = ⟪x,y⟫ := by
  simp only [row_apply,realVec_apply,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]

def realCov : (E n →L[ℝ] ℝ) ≃ₗ[ℝ] VecK ℝ n where
  toFun p i := p (axis i)
  invFun t := (LinearMap.toContinuousLinearMap ((row t).comp realVec.toLinearMap))
  left_inv p := by
    apply ContinuousLinearMap.ext
    intro x
    change ∑ i, x i * p (axis i) = p x
    simpa using congrArg p (sum_axis x)
  right_inv t := by
    funext i
    change row t (realVec (axis i)) = t i
    rw [realVec_axis,row_axis]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_cov (p : E n →L[ℝ] ℝ) (x : E n) : row (realCov p) (realVec x) = p x :=
  DFunLike.congr_fun (realCov.symm_apply_apply p) x

/-- Real coordinate data with the unused tail set equal to zero. -/
def data (X : Lift n k r) : DataK ℝ n k where
  q := realVec X.1.1
  p := realCov X.2
  b s i J := if h : s < r+1 then realVec (X.1.2 i ⟨⟨s,h⟩,J⟩) else 0

theorem data_b (X : Lift n k r) (h : s < r+1) (i J) :
    (data X).b s i J = realVec (X.1.2 i ⟨⟨s,h⟩,J⟩) := by
  simp only [data,dite_eq_left h]

theorem truncate_b (X : Lift n k (r+1)) (h : s < r+1) :
    (data (truncate X)).b s = (data X).b s := by
  funext i J
  rw [data_b _ h,data_b _ (by omega)]
  rfl

theorem data_P (X : Lift n k r) (y : E n) : (data X).P (realVec y) = X.2 y := row_cov _ _

theorem data_F (X : Lift n k r) :
    (data X).F = cols (fun i => realVec (value X.1.2 i)) := by
  apply ext_axes
  intro i
  rw [DataK.F,fields_axis,cols_axis,data_b _ (by omega)]
  rfl

theorem data_W (X : Lift n k r) (v : E k) :
    (data X).W (realVec v) = realVec (baseVelocity X.1.2 v) := by
  rw [DataK.W,data_F,cols_aff,baseVelocity,map_add,map_sum]
  simp only [map_smul,realVec_apply]

theorem data_J_axis (X : Lift n k (r+1)) (i : Fin (k+1)) (y : E n) :
    (data X).J (axisK i) (realVec y) = realVec (jac X.1.2 i y) := by
  rw [DataK.J,jacsK_cols,cols_axis,cols_apply,jac,sum_apply,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ContinuousLinearMap.smulRight_apply,map_smul,data_b _ (by omega)]
  rfl

theorem data_A (X : Lift n k (r+1)) (v : E k) (y : E n) :
    (data X).A (realVec v) (realVec y) = realVec (jacVelocity X.1.2 v y) := by
  rw [DataK.A,jac_sum,Fin.sum_univ_succ,aff_first,one_smul,data_J_axis,jacVelocity]
  simp only [add_apply,sum_apply,smul_apply,map_add,map_sum,map_smul,aff_succ,
    data_J_axis,realVec_apply]

end Fuller.Algebraic
