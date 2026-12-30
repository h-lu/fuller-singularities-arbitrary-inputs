module

public import Fuller.Coordinates
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {I ι : Type*} (U : Ultrafilter I)

abbrev Ultra := Germ (U : Filter I) ℝ

scoped instance ultraAlgebra : Algebra ℝ (Ultra U) where
  algebraMap := (Germ.coeRingHom (U : Filter I)).comp (Pi.constRingHom I ℝ)
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := Germ.inductionOn x fun _ => rfl

def atU (f : I → ℝ) : Ultra U := Germ.ofFun f

theorem atU_eq {f g : I → ℝ} : atU U f = atU U g ↔ ∀ᶠ i in (U : Filter I), f i = g i :=
  Germ.coe_eq

theorem atU_eq_zero {f : I → ℝ} : atU U f = 0 ↔ ∀ᶠ i in (U : Filter I), f i = 0 :=
  atU_eq U (g := fun _ => 0)

theorem atU_ne_zero {f : I → ℝ} : atU U f ≠ 0 ↔ ∀ᶠ i in (U : Filter I), f i ≠ 0 :=
  (not_congr (atU_eq_zero U)).trans Ultrafilter.eventually_not.symm

@[simp] theorem atU_add (f g : I → ℝ) :
    atU U (fun i => f i + g i) = atU U f + atU U g := rfl

@[simp] theorem atU_neg (f : I → ℝ) : atU U (fun i => -f i) = -atU U f := rfl

@[simp] theorem atU_mul (f g : I → ℝ) :
    atU U (fun i => f i * g i) = atU U f * atU U g := rfl

@[simp] theorem atU_sum (s : Finset ι) (f : I → ι → ℝ) :
    atU U (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, atU U (fun i => f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert a s ha ih => simp only [Finset.sum_insert ha,atU_add,ih]

def values (f : I → ι → ℝ) : ι → Ultra U := fun j => atU U (fun i => f i j)

theorem values_push (x : I → ι → ℝ) (y : I → ℝ) :
    values U (fun i => push (x i) (y i)) = push (values U x) (atU U y) := by
  funext j
  cases j <;> rfl

open MvPolynomial

theorem atU_poly (p : MvPolynomial ι ℝ) (x : I → ι → ℝ) :
    atU U (fun i => aeval (x i) p) = aeval (values U x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [aeval_C]; rfl
  | add p q hp hq => simp only [map_add,atU_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,atU_mul,hp,aeval_X]; rfl

theorem atU_lin [Fintype ι] (p : MvPolynomial ι ℝ) (x v : I → ι → ℝ) :
    atU U (fun i => lin p (x i) (v i)) = lin p (values U x) (values U v) := by
  simp only [lin_apply,atU_sum,atU_mul,atU_poly]
  rfl

end Fuller.Algebraic
