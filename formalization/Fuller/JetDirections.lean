module

public import Fuller.Kinematics

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] [Algebra ℝ K] {n k s r : ℕ} (a : DataK K n k)

def dF : Dir K →ₗ[K] FieldK K n k := fieldsK.toLinearMap.comp (dBlock (a.b 0))
def dJ : Dir K →ₗ[K] JacK K n k := jacsK.toLinearMap.comp (dBlock (a.b 1))
def dP (Z : Dir K) : Dual K (VecK K n) := row (variation a.p Z)

theorem dF_zero {Z : Dir K} : a.dF Z = 0 ↔ dBlock (a.b 0) Z = 0 :=
  fieldsK.map_eq_zero_iff
theorem dJ_zero {Z : Dir K} : a.dJ Z = 0 ↔ dBlock (a.b 1) Z = 0 :=
  jacsK.map_eq_zero_iff

theorem fixedP {Z : Dir K} (h : a.low s Z = 0) : a.dP Z = 0 :=
  row_eq_zero.mpr (a.low_zero.mp h).2.1
theorem fixedF {Z : Dir K} (h : a.low 1 Z = 0) : a.dF Z = 0 :=
  a.dF_zero.mpr (a.low_succ.mp h).2
theorem fixedJ {Z : Dir K} (h : a.low 2 Z = 0) : a.dJ Z = 0 :=
  a.dJ_zero.mpr (a.low_succ.mp h).2

theorem derive_F (Z : Dir K) (u : VecK K (k+1)) :
    variation (a.F u) Z = a.dF Z u + a.F (variation u Z) := d_fieldsK _ _ _

theorem derive_C (Z : Dir K) (z : VecK K k) :
    variation (a.C z) Z = a.dF Z (inc z) + a.C (variation z Z) := by
  rw [← F_inc,derive_F,d_inc]; rfl

theorem derive_W (Z : Dir K) (v : VecK K k) :
    variation (a.W v) Z = a.dF Z (aff v) + a.C (variation v Z) := by
  rw [W,derive_F,d_aff]; rfl

theorem derive_P (Z : Dir K) (x : VecK K n) :
    Z (a.P x) = a.P (variation x Z) + a.dP Z x := d_row _ _ _

theorem derive_J (Z : Dir K) (u : VecK K (k+1)) (x : VecK K n) :
    variation (a.J u x) Z =
      a.dJ Z u x + a.J u (variation x Z) + a.J (variation u Z) x :=
  d_jacsK _ _ _ _

theorem derive_A (Z : Dir K) (v : VecK K k) (x : VecK K n) :
    variation (a.A v x) Z =
      a.dJ Z (aff v) x + a.A v (variation x Z) + a.J (inc (variation v Z)) x := by
  rw [A,derive_J,d_aff]

def nextJ (v : VecK K k) : JacK K n k := jacsK (contract (a.W v) (a.b 2))

/-- Exact algebraic coordinates of the total derivative at a control v. -/
structure Motion (s : ℕ) (D : Dir K) (v : VecK K k) : Prop extends
    a.Advances s D (a.W v) where
  adjoint : ∀ y, a.dP D y = - a.P (a.A v y)

variable {a} {D : Dir K} {v : VecK K k}

theorem Motion.field (h : a.Motion s D v) (hs : 1 ≤ s) (u) :
    a.dF D u = a.J u (a.W v) := by
  change fieldsK (dBlock (a.b 0) D) u = _
  rw [h.array 0 hs,contract_first]; rfl

theorem Motion.jac (h : a.Motion s D v) (hs : 2 ≤ s) : a.dJ D = a.nextJ v := by
  change jacsK (dBlock (a.b 1) D) = _
  rw [h.array 1 hs]; rfl

theorem Motion.freeze (h : a.Motion s D v) {Z : Dir K}
    (hz : a.low 2 Z = 0) (hv : variation v Z = 0) :
    variation (a.W v) Z = 0 ∧ variation (variation a.p D) Z = 0 := by
  constructor
  · rw [derive_W,a.fixedF (a.low_succ.mp hz).1,hv,map_zero,LinearMap.zero_apply,zero_add]
  · refine variation_zero.mpr fun i => ?_
    have he : variation a.p D i = -a.P (a.A v (axisK i)) :=
      (row_axis _ i).symm.trans (h.adjoint _)
    rw [he,map_neg,derive_P,derive_A,a.fixedP hz,a.fixedJ hz,hv,d_axis]
    simp

theorem Motion.shortage (h : a.Motion s D v) (hr : 1 ≤ r) (hr' : r ≤ s)
    (hw : a.W v ≠ 0) (ht : a.missing s = 0) :
    a.missing r ≤ extra (a.low (r+1)) (variation v) :=
  h.toAdvances.telescope hr' hw _ ht fun _ hz => h.freeze (a.low_mono (by omega) hz)

theorem Motion.field_rank (h : a.Motion s D v) (hw : a.W v ≠ 0) (ht : a.missing s = 0) :
    a.arraysOnly.missing 0 < rk a.F := by
  refine h.toAdvances.value_lt hw ht a.F.range ⟨aff v,rfl⟩ fun Z hz => ?_
  rw [derive_W,a.dF_zero.mpr hz,LinearMap.zero_apply,zero_add]
  exact ⟨_,rfl⟩

end DataK
end Fuller.Algebraic
