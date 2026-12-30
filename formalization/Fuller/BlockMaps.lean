module

public import Fuller.AffineControl

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] {n k r : ℕ}

abbrev FieldK (K : Type) [Field K] (n k : ℕ) :=
  VecK K (k+1) →ₗ[K] VecK K n
abbrev MatK (K : Type) [Field K] (n : ℕ) :=
  VecK K n →ₗ[K] VecK K n
abbrev JacK (K : Type) [Field K] (n k : ℕ) :=
  VecK K (k+1) →ₗ[K] MatK K n

def fieldsK : Block K n k 0 ≃ₗ[K] FieldK K n k where
  toFun A := cols fun i => A i Sym.nil
  invFun F i _ := F (axisK i)
  left_inv A := by
    funext i J
    simp only [cols_axis,Subsingleton.elim J Sym.nil]
  right_inv F := by apply ext_axes; simp
  map_add' A B := by apply ext_axes; simp
  map_smul' c A := by apply ext_axes; simp

def jacsK : Block K n k 1 ≃ₗ[K] JacK K n k where
  toFun A := cols fun i => cols fun l => A i (Sym.oneEquiv l)
  invFun F i J := F (axisK i) (axisK (Sym.oneEquiv.symm J))
  left_inv A := by funext i J; simp only [cols_axis,Equiv.apply_symm_apply]
  right_inv F := by apply ext_axes; intro i; apply ext_axes; intro j; simp only [cols_axis,Equiv.symm_apply_apply]
  map_add' A B := by apply ext_axes; intro i; apply ext_axes; intro j; simp only [cols_axis,LinearMap.add_apply]; rfl
  map_smul' c A := by apply ext_axes; intro i; apply ext_axes; intro j; simp only [cols_axis,LinearMap.smul_apply]; rfl

theorem fieldsK_cols (A : Block K n k 0) : fieldsK A = cols fun i => A i Sym.nil := rfl
theorem jacsK_cols (A : Block K n k 1) :
    jacsK A = cols fun i => cols fun l => A i (Sym.cons l Sym.nil) := rfl

theorem fields_axis (A : Block K n k 0) (i) : fieldsK A (axisK i) = A i Sym.nil := by
  rw [fieldsK_cols,cols_axis]

theorem jacs_axis (A : Block K n k 1) (i l) :
    jacsK A (axisK i) (axisK l) = A i (Sym.cons l Sym.nil) := by
  rw [jacsK_cols,cols_axis,cols_axis]

theorem jac_sum (A : JacK K n k) (z : VecK K (k+1)) (x : VecK K n) :
    A z x = ∑ i, z i • A (axisK i) x := by
  conv_lhs => arg 1; rw [← expand z]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]

theorem contract_first (A : Block K n k 1) (W : VecK K n) (z : VecK K (k+1)) :
    fieldsK (contract W A) z = jacsK A z W := by
  rw [fieldsK_cols,cols_apply,jac_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [jacsK_cols,cols_axis]; rfl

variable [Algebra ℝ K]

theorem d_fieldsK (Z : Dir K) (A : Block K n k 0) (z : VecK K (k+1)) :
    variation (fieldsK A z) Z = fieldsK (dBlock A Z) z + fieldsK A (variation z Z) := by
  rw [fieldsK_cols,d_cols]
  rfl

theorem d_jacsK (Z : Dir K) (A : Block K n k 1) (z : VecK K (k+1)) (x : VecK K n) :
    variation (jacsK A z x) Z = jacsK (dBlock A Z) z x +
      jacsK A z (variation x Z) + jacsK A (variation z Z) x := by
  let B (i : Fin (k+1)) := jacsK A (axisK i)
  have he : jacsK A z x = cols (fun i => B i x) z := jac_sum (jacsK A) z x
  rw [he,d_cols,cols_apply,cols_apply,jac_sum,jac_sum,jac_sum]
  simp only [B,jacsK_cols,cols_axis,d_cols,smul_add,Finset.sum_add_distrib]
  rfl

end Fuller.Algebraic
