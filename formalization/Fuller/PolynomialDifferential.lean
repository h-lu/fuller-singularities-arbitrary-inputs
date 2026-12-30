module

public import Fuller.Relation

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open MvPolynomial
variable {ι : Type*}

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable [Fintype ι]
section
omit [CharZero K]

def lin (p : MvPolynomial ι ℝ) (x : ι → K) : (ι → K) →ₗ[K] K where
  toFun v := ∑ i, aeval x (pderiv i p) * v i
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := by simp [mul_left_comm,Finset.mul_sum]

theorem lin_apply (p : MvPolynomial ι ℝ) (x v : ι → K) :
    lin p x v = ∑ i, aeval x (pderiv i p) * v i := rfl

theorem lin_C (x v : ι → K) (r : ℝ) : lin (C r) x v = 0 := by simp [lin_apply]

theorem lin_X (x v : ι → K) (i : ι) : lin (X i) x v = v i := by
  classical
  simp [lin_apply,pderiv_X,Pi.single_apply,ite_mul]

theorem lin_add (p q : MvPolynomial ι ℝ) (x v : ι → K) :
    lin (p+q) x v = lin p x v + lin q x v := by simp [lin_apply,add_mul,Finset.sum_add_distrib]

theorem lin_mul (p q : MvPolynomial ι ℝ) (x v : ι → K) :
    lin (p*q) x v = aeval x p * lin q x v + aeval x q * lin p x v := by
  rw [lin_apply,lin_apply,lin_apply,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

theorem eval_pair (x v : ι → K) (p : MvPolynomial ι ℝ) :
    aeval (fun i => pair (x i) (v i)) p = pair (aeval x p) (lin p x v) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [aeval_C,aeval_C,lin_C]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,lin_add]; rfl
  | mul_X p j hp => rw [map_mul,hp,aeval_X,map_mul,lin_mul,aeval_X,lin_X,pair_mul]

theorem derivation_eval (D : Dir K) (x : ι → K) (p : MvPolynomial ι ℝ) :
    D (aeval x p) = lin p x (fun i => D (x i)) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [aeval_C,lin_C,D.map_algebraMap]
  | add p q hp hq => rw [map_add,map_add,lin_add,hp,hq]
  | mul_X p j hp => rw [map_mul,D.leibniz,hp,lin_mul,aeval_X,lin_X]; rfl

end

theorem direction_of_tangent (x v : ι → K)
    (h : ∀ p : MvPolynomial ι ℝ, aeval x p = 0 → lin p x v = 0) :
    ∃ D : Dir K, ∀ i, D (x i) = v i := by
  apply direction_exists
  intro p hp
  rw [eval_pair,h p hp,hp]
  rfl

end Fuller.Algebraic
