module

public import Fuller.Ultra
public import Fuller.Dimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open MvPolynomial
open scoped Topology
variable {Y ι I : Type} [Fintype ι]

/-- The dimension test ranges over all ultrafilters of actual points of a set.
The coordinates in the test are always real-valued. -/
def AtMost (c : Y → ι → ℝ) (S : Set Y) (m : ℕ) : Prop :=
  ∀ ⦃I : Type⦄ (U : Ultrafilter I) (x : I → Y), (∀ᶠ i in (U : Filter I), x i ∈ S) →
    rk (variation (values U (fun i => c (x i)))) ≤ m

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem strict_poly (p : MvPolynomial ι ℝ) (c : ι → Y →L[ℝ] ℝ) (x : Y) :
    ∃ L : Y →L[ℝ] ℝ, HasStrictFDerivAt (fun z => aeval (fun i => c i z) p) L x ∧
      ∀ v, L v = lin p (fun i => c i x) (fun i => c i v) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0,?_,fun v => (lin_C ..).symm⟩
    simp only [aeval_C]
    exact hasStrictFDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨P,hP,hP'⟩ := hp
    obtain ⟨Q,hQ,hQ'⟩ := hq
    refine ⟨P+Q,?_,fun v => by rw [add_apply,hP',hQ',lin_add]⟩
    simp only [map_add]
    exact hP.add hQ
  | mul_X p j hp =>
    obtain ⟨P,hP,hP'⟩ := hp
    refine ⟨aeval (fun i => c i x) p • c j + c j x • P,?_,?_⟩
    · simp only [map_mul,aeval_X]
      exact hP.mul (c j).hasStrictFDerivAt
    · intro v
      simp only [add_apply,smul_apply,smul_eq_mul,
        hP',lin_mul,lin_X,aeval_X]

theorem strict_coord (p : MvPolynomial ι ℝ) (c : Y →L[ℝ] (ι → ℝ)) (x : Y) :
    ∃ L : Y →L[ℝ] ℝ, HasStrictFDerivAt (fun z => aeval (c z) p) L x ∧
      ∀ v, L v = lin p (c x) (c v) :=
  strict_poly p (fun j => (ContinuousLinearMap.proj j).comp c) x

end Fuller.Algebraic
