module

public import Fuller.Commutation

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] {n k m : ℕ} {Y : Type} [AddCommGroup Y] [Module K Y]

def axisK (i : Fin n) : VecK K n := Pi.single i 1

theorem axisK_apply (i j : Fin n) : (axisK i : VecK K n) j = if j = i then 1 else 0 :=
  Pi.single_apply ..

theorem expand (v : VecK K n) : ∑ i, v i • (axisK i : VecK K n) = v := by
  funext i
  simp [Finset.sum_apply,axisK_apply]

def cols : (Fin n → Y) ≃ₗ[K] (VecK K n →ₗ[K] Y) where
  toFun b :=
    { toFun := fun v => ∑ i, v i • b i
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp [mul_smul,Finset.smul_sum] }
  invFun L i := L (axisK i)
  left_inv b := by funext j; simp [axisK_apply,ite_smul]
  right_inv L := by
    apply LinearMap.ext
    intro v
    change ∑ i, v i • L (axisK i) = L v
    simp_rw [← map_smul,← map_sum,expand]
  map_add' b d := by
    apply LinearMap.ext
    intro v
    change (∑ i, v i • (b i + d i)) = (∑ i, v i • b i) + ∑ i, v i • d i
    simp [smul_add,Finset.sum_add_distrib]
  map_smul' a b := by
    apply LinearMap.ext
    intro v
    change (∑ i, v i • a • b i) = a • ∑ i, v i • b i
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem cols_apply (b : Fin n → Y) (v : VecK K n) : cols b v = ∑ i, v i • b i := rfl

@[simp] theorem cols_axis (b : Fin n → Y) (i : Fin n) :
    cols b (axisK i : VecK K n) = b i :=
  congrFun (cols.symm_apply_apply b) i

theorem ext_axes {A B : VecK K n →ₗ[K] Y} (h : ∀ i, A (axisK i) = B (axisK i)) : A = B :=
  cols.symm.injective (funext h)

def row (p : VecK K n) : Dual K (VecK K n) := cols p
def asVec (φ : Dual K (VecK K n)) : VecK K n := cols.symm φ

@[simp] theorem row_asVec (φ : Dual K (VecK K n)) : row (asVec φ) = φ := cols.apply_symm_apply _
@[simp] theorem asVec_row (p : VecK K n) : asVec (row p) = p := cols.symm_apply_apply _
@[simp] theorem row_axis (p : VecK K n) (i) : row p (axisK i) = p i := cols_axis _ _
theorem row_apply (p x : VecK K n) : row p x = ∑ i, x i * p i := rfl

theorem row_symm (p x : VecK K n) : row p x = row x p := by
  simp only [row_apply,mul_comm]

theorem row_eq_zero {x : VecK K n} : row x = 0 ↔ x = 0 := cols.map_eq_zero_iff

variable [Algebra ℝ K]

theorem d_axis (D : Dir K) (i : Fin n) : variation (axisK i) D = 0 := by
  funext j
  rw [variation_apply,axisK_apply]
  split <;> simp

theorem d_row (Z : Dir K) (p x : VecK K n) :
    Z (row p x) = row p (variation x Z) + row (variation p Z) x := by
  simp only [row_apply,map_sum,Z.leibniz,smul_eq_mul,variation_apply,Finset.sum_add_distrib]
  rw [add_comm]
  simp only [mul_comm]

theorem d_forms (Z : Dir K) (p : Dual K (VecK K n)) (x : VecK K n) :
    Z (p x) = p (variation x Z) + row (variation (asVec p) Z) x := by
  simpa only [row_asVec] using d_row Z (asVec p) x

theorem d_cols (Z : Dir K) (b : Fin m → VecK K n) (v : VecK K m) :
    variation (cols b v) Z =
      cols (fun i => variation (b i) Z) v + cols b (variation v Z) := by
  funext j
  simp only [variation_apply,cols_apply,Finset.sum_apply,Pi.smul_apply,Pi.add_apply,
    smul_eq_mul,map_sum,Z.leibniz,Finset.sum_add_distrib]
  simp only [mul_comm]

end Fuller.Algebraic
