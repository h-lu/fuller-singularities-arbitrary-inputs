module

public import Fuller.Kinematics
public import Fuller.Interpolation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

variable [CharZero K] {a}

theorem regular_even (h : a.nullity = 0) : k % 2 = 0 := by
  by_contra hn
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  let M : Matrix (Fin k) (Fin k) K := Matrix.of fun i j => a.H (axisK j) (axisK i)
  have ht : M.transpose = -M := Matrix.ext fun _ _ => a.H_skew _ _
  have hd := Matrix.det_transpose M
  rw [ht,Matrix.det_neg,Fintype.card_fin,ho.neg_one_pow,neg_one_mul] at hd
  have h₂ : 2 * M.det = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact hd
  obtain ⟨u,hu,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    ((mul_eq_zero.mp h₂).resolve_left two_ne_zero)
  apply hu
  apply subspace_zero h
  change a.H u = 0
  apply ext_axes
  intro i
  change a.H u (axisK i) = 0
  calc
    _ = a.H (∑ j, u j • axisK j) (axisK i) := by rw [expand]
    _ = M.mulVec u i := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm (u j) _
    _ = 0 := congrFun he i

end DataK
end Fuller.Algebraic
