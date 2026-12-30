module

public import Fuller.RealTotal

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

theorem data_line_b (X T : Lift n k r) (t : ℝ) (h : s < r+1) :
    (data (X + t • T)).b s = (data X).b s + t • (data T).b s := by
  funext i J
  simp only [data_b _ h,Pi.add_apply,Pi.smul_apply]
  rfl

theorem data_line_F (X T : Lift n k r) (t : ℝ) :
    (data (X + t • T)).F = (data X).F + t • (data T).F := by
  rw [DataK.F,data_line_b _ _ _ (by omega),map_add,map_smul]
  rfl

theorem data_line_J (X T : Lift n k (r+1)) (t : ℝ) :
    (data (X + t • T)).J = (data X).J + t • (data T).J := by
  rw [DataK.J,data_line_b _ _ _ (by omega),map_add,map_smul]
  rfl

theorem data_line_P (X T : Lift n k r) (t : ℝ) :
    (data (X + t • T)).P = (data X).P + t • (data T).P := by
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := realVec.surjective y
  rw [data_P,LinearMap.add_apply,LinearMap.smul_apply,data_P,data_P]
  rfl

theorem line_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x y : V) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const y)
  rw [zero_add,one_smul] at h
  exact h

theorem line_apply {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B C : V →ₗ[ℝ] Y) {x : ℝ → V} {dx : V} (h : HasDerivAt x dx 0) :
    HasDerivAt (fun t : ℝ => (B + t • C) (x t)) (C (x 0) + B dx) 0 := by
  have hb : HasDerivAt (fun t => B (x t)) (B dx) 0 :=
    B.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have hc : HasDerivAt (fun t => C (x t)) (C dx) 0 :=
    C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
  have he := hb.add ((hasDerivAt_id (0 : ℝ)).smul hc)
  rw [id_eq,zero_smul,zero_add,one_smul,add_comm (B dx)] at he
  exact he

theorem gamma_line_deriv (X T : Lift n k 1) (u z : VecK ℝ (k+1)) :
    HasDerivAt (fun t : ℝ => (data (X+t • T)).gamma u z)
      ((data X).diffGamma u z (data T).P (data T).F (data T).J) 0 := by
  have hJ (u z : VecK ℝ (k+1)) :
      HasDerivAt (fun t : ℝ => (data (X+t • T)).J z ((data (X+t • T)).F u))
        ((data T).J z ((data X).F u) + (data X).J z ((data T).F u)) 0 := by
    simp only [data_line_J,data_line_F,LinearMap.add_apply,LinearMap.smul_apply]
    simpa only [zero_smul,add_zero,LinearMap.add_apply,LinearMap.smul_apply] using
      line_apply ((data X).J z) ((data T).J z) (line_deriv ((data X).F u) ((data T).F u))
  simp only [DataK.gamma_apply,data_line_P]
  simpa only [zero_smul,add_zero,Pi.sub_apply,DataK.diffGamma] using
    line_apply (data X).P (data T).P ((hJ u z).sub (hJ z u))

/-- Agreement with the derivative in the reviewed endpoint definition,
with the arguments e and w held fixed. -/
theorem data_rate (X : Lift n k 2) (e w v : E k) :
    (data X).rate (realVec e) (realVec w) (realVec v) = alphaRate X e w v := by
  let f := fun Y : Lift n k 1 => drift Y - goh Y w
  let Y := truncate X
  let T := total X v
  have hd : Differentiable ℝ f := (residual_fixed w).differentiable (by simp)
  have ht := (hd (Y+(0 : ℝ) • T)).hasFDerivAt.comp_hasDerivAt 0 (line_deriv Y T)
  have he := (hasDerivAt_const (0 : ℝ) e).inner ℝ ht
  simp only [zero_smul,add_zero,inner_zero_left,Function.comp_apply] at he
  have hg := gamma_line_deriv Y T (aff (realVec w)) (inc (realVec e))
  simp only [data_residual] at hg
  unfold Y T at hg
  rw [data_diffGamma] at hg
  exact hg.unique he

end Fuller.Algebraic
