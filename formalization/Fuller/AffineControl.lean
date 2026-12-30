module

public import Fuller.Columns

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] {n k : ℕ}

def inc : VecK K k →ₗ[K] VecK K (k+1) where
  toFun z := Fin.cons 0 z
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp

def aff (v : VecK K k) : VecK K (k+1) := Fin.cons 1 v

@[simp] theorem inc_first (z : VecK K k) : inc z 0 = 0 := rfl
@[simp] theorem inc_succ (z : VecK K k) (i : Fin k) : inc z i.succ = z i := rfl
@[simp] theorem aff_first (v : VecK K k) : aff v 0 = 1 := rfl
@[simp] theorem aff_succ (v : VecK K k) (i : Fin k) : aff v i.succ = v i := rfl

theorem inc_axis (i : Fin k) : inc (axisK i : VecK K k) = axisK i.succ := by
  funext j
  cases j using Fin.cases <;> simp [axisK_apply,Ne.symm (Fin.succ_ne_zero i)]

theorem aff_add (v z : VecK K k) : aff (v + z) = aff v + inc z := by
  funext i
  cases i using Fin.cases <;> simp

theorem aff_sub (v w : VecK K k) : aff v - aff w = inc (v-w) := by
  funext i
  cases i using Fin.cases <;> simp

/-- Coefficients in the decomposition along (1,v) and the controlled plane. -/
def side (v : VecK K k) : VecK K (k+1) →ₗ[K] VecK K k where
  toFun u i := u i.succ - u 0 * v i
  map_add' x y := by funext i; simp; ring
  map_smul' a x := by funext i; simp; ring

@[simp] theorem side_aff (v : VecK K k) : side v (aff v) = 0 := by
  funext i
  change aff v i.succ - aff v 0 * v i = 0
  simp

@[simp] theorem side_inc (v z : VecK K k) : side v (inc z) = z := by
  funext i
  change inc z i.succ - inc z 0 * v i = z i
  simp

theorem split_aff (v : VecK K k) (u : VecK K (k+1)) :
    u = u 0 • aff v + inc (side v u) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [Pi.add_apply,Pi.smul_apply,aff_succ,inc_succ,smul_eq_mul]
    change u j.succ = u 0 * v j + (u j.succ - u 0 * v j)
    abel

def assemble {Y : Type} [AddCommGroup Y] [Module K Y]
    (v : VecK K k) (x : Y) (C : VecK K k →ₗ[K] Y) : VecK K (k+1) →ₗ[K] Y :=
  (LinearMap.proj 0).smulRight x + C.comp (side v)

@[simp] theorem assemble_aff {Y : Type} [AddCommGroup Y] [Module K Y]
    (v : VecK K k) (x : Y) (C : VecK K k →ₗ[K] Y) : assemble v x C (aff v) = x := by
  simp [assemble]

@[simp] theorem assemble_inc {Y : Type} [AddCommGroup Y] [Module K Y]
    (v z : VecK K k) (x : Y) (C : VecK K k →ₗ[K] Y) : assemble v x C (inc z) = C z := by
  simp [assemble]

theorem cols_aff {Y : Type} [AddCommGroup Y] [Module K Y]
    (b : Fin (k+1) → Y) (v : VecK K k) : cols b (aff v) = b 0 + ∑ i, v i • b i.succ := by
  rw [cols_apply,Fin.sum_univ_succ,aff_first,one_smul]
  rfl

theorem cols_inc {Y : Type} [AddCommGroup Y] [Module K Y]
    (b : Fin (k+1) → Y) (z : VecK K k) : cols b (inc z) = ∑ i, z i • b i.succ := by
  rw [cols_apply,Fin.sum_univ_succ,inc_first,zero_smul,zero_add]
  rfl

variable [Algebra ℝ K]

theorem d_inc (Z : Dir K) (z : VecK K k) : variation (inc z) Z = inc (variation z Z) := by
  funext i
  cases i using Fin.cases <;> simp [variation_apply]

theorem d_aff (Z : Dir K) (v : VecK K k) : variation (aff v) Z = inc (variation v Z) := by
  funext i
  cases i using Fin.cases <;> simp [variation_apply]

theorem d_add (Z : Dir K) (x y : VecK K n) :
    variation (x+y) Z = variation x Z + variation y Z := by
  funext i
  simp [variation_apply]

theorem d_sub (Z : Dir K) (x y : VecK K n) :
    variation (x-y) Z = variation x Z - variation y Z := by
  funext i
  simp [variation_apply]

end Fuller.Algebraic
