module

public import Fuller.PolynomialDifferential
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open MvPolynomial
variable {ι : Type*}

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

def push (x : ι → K) (y : K) : Option ι → K := fun i => i.elim y x

section
omit [CharZero K]

theorem eval_push (x : ι → K) (y : K) (p : MvPolynomial (Option ι) ℝ) :
    aeval (push x y) p = Polynomial.eval₂ (aeval x).toRingHom y (optionEquivLeft ℝ ι p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [aeval_C,optionEquivLeft_C,Polynomial.eval₂_C]; exact (aeval_C x r).symm
  | add p q hp hq => rw [map_add,map_add,Polynomial.eval₂_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,Polynomial.eval₂_mul,aeval_X]
    cases j with
    | none => rw [optionEquivLeft_X_none,Polynomial.eval₂_X]; rfl
    | some i =>
      rw [optionEquivLeft_X_some,Polynomial.eval₂_C]
      simp [push]

omit [Algebra ℝ K] in
/-- Remove factors of the last indeterminate. The resulting relation
does not vanish identically when this indeterminate is set to zero. -/
theorem divide_last {R : Type*} [CommRing R] [Nontrivial R] (φ : R →+* K)
    {y : K} (hy : y ≠ 0) (p : Polynomial R) (hn : p ≠ 0) (hz : Polynomial.eval₂ φ y p = 0) :
    ∃ q : Polynomial R, Polynomial.eval₂ φ y q = 0 ∧ q.coeff 0 ≠ 0 := by
  induction p using WellFounded.induction (measure (fun q : Polynomial R => q.natDegree)).wf with
  | h p ih =>
    by_cases h : p.coeff 0 = 0
    · obtain ⟨q,rfl⟩ := Polynomial.X_dvd_iff.mpr h
      have hq : q ≠ 0 := fun he => hn (by rw [he,mul_zero])
      have hl : q.natDegree < (Polynomial.X * q).natDegree := by
        rw [Polynomial.natDegree_X_mul hq]; exact Nat.lt_succ_self _
      rw [Polynomial.eval₂_mul,Polynomial.eval₂_X] at hz
      exact ih _ hl hq ((mul_eq_zero.mp hz).resolve_left hy)
    · exact ⟨p,hz,h⟩

theorem relation_off_zero {x : ι → K} {y : K} (hy : y ≠ 0)
    (h : ¬ AlgebraicIndependent ℝ (push x y)) :
    ∃ p : MvPolynomial (Option ι) ℝ, aeval (push x y) p = 0 ∧
      (optionEquivLeft ℝ ι p).coeff 0 ≠ 0 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p,hp,hn⟩ := h
  rw [eval_push] at hp
  have hn' : optionEquivLeft ℝ ι p ≠ 0 :=
    fun hz => hn ((optionEquivLeft ℝ ι).injective (hz.trans (map_zero _).symm))
  obtain ⟨q,hq,hq'⟩ := divide_last _ hy _ hn' hp
  refine ⟨(optionEquivLeft ℝ ι).symm q,?_,?_⟩
  · rw [eval_push,AlgEquiv.apply_symm_apply]; exact hq
  · rw [AlgEquiv.apply_symm_apply]; exact hq'

variable [Fintype ι]

theorem lin_push (x v : ι → K) (y w : K) (p : MvPolynomial (Option ι) ℝ) :
    lin p (push x y) (push v w) = aeval (push x y) (pderiv none p) * w +
      ∑ i, aeval (push x y) (pderiv (some i) p) * v i := by
  rw [lin_apply,Fintype.sum_option]
  rfl

end

theorem relation_last [Fintype ι] {x : ι → K} {y : K} (hx : AlgebraicIndependent ℝ x)
    (h : ¬ AlgebraicIndependent ℝ (push x y)) :
    ∃ p : MvPolynomial (Option ι) ℝ, aeval (push x y) p = 0 ∧
      aeval (push x y) (pderiv none p) ≠ 0 := by
  classical
  obtain ⟨p,hz,i,hi⟩ := regular_relation h
  refine ⟨p,hz,?_⟩
  cases i with
  | none => exact hi
  | some j =>
    intro h₀
    obtain ⟨D,hD⟩ := free_of_independent hx (Pi.single j 1)
    have he := derivation_eval D (push x y) p
    have hf : (fun i => D (push x y i)) = push (Pi.single j 1) (D y) := by
      funext i
      cases i with
      | none => rfl
      | some i => exact hD i
    rw [hf,lin_push,h₀,hz,map_zero,zero_mul,zero_add] at he
    exact hi (by simpa [Pi.single_apply] using he.symm)

end Fuller.Algebraic
