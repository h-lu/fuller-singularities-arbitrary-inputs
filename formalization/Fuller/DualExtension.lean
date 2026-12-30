module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.CancelLeads
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Order.Zorn

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Polynomial
open scoped DualNumber
variable {K : Type*} [Field K] {R : Subring (DualNumber K)}

def proj (K : Type*) [Field K] : DualNumber K →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom

def base (R : Subring (DualNumber K)) : R →+* K := (proj K).comp R.subtype

def Graph (R : Subring (DualNumber K)) : Prop :=
  ∀ x ∈ R, proj K x = 0 → x = 0

theorem Graph.injective (h : Graph R) : Function.Injective (base R) := by
  intro x y he
  apply Subtype.ext
  apply sub_eq_zero.mp
  exact h _ (R.sub_mem x.property y.property) (by rw [map_sub]; exact sub_eq_zero.mpr he)

theorem proj_eval (y : DualNumber K) (p : Polynomial R) :
    proj K (eval₂ R.subtype y p) = eval₂ (base R) (proj K y) p := hom_eval₂ .. 

theorem square_zero_lift (x : DualNumber K) (hx : proj K x = 0) :
    x ^ 2 = 0 := by
  change x.fst = 0 at hx
  apply TrivSqZeroExt.ext <;> simp [sq,hx]

/-- Lift a simple root through the square-zero projection. -/
theorem lift_root {x : K} {p : Polynomial R}
    (he : eval₂ (base R) x p = 0) (hd : eval₂ (base R) x (derivative p) ≠ 0) :
    ∃ y : DualNumber K, proj K y = x ∧ eval₂ R.subtype y p = 0 := by
  let u : DualNumber K := (x,0)
  let a := eval₂ R.subtype u p
  let b := eval₂ R.subtype u (derivative p)
  have hu : proj K u = x := rfl
  have ha : proj K a = 0 := by rw [show a = _ from rfl,proj_eval,hu,he]
  have hb : proj K b ≠ 0 := by unfold b; rwa [proj_eval,hu]
  have hi : IsUnit b := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hb)
  obtain ⟨c,hc⟩ := hi.exists_right_inv
  let d := -(c*a)
  have hdz : proj K d = 0 := by simp [d,ha]
  refine ⟨u+d,by rw [map_add,hu,hdz,add_zero],?_⟩
  rw [eval₂_eq_eval_map,eval_add_of_sq_eq_zero _ _ _ (square_zero_lift d hdz),
    derivative_map,← eval₂_eq_eval_map,← eval₂_eq_eval_map]
  change a + b * -(c*a) = 0
  rw [mul_neg,← mul_assoc,hc,one_mul,add_neg_cancel]

theorem Graph.leading_unit (h : Graph R) {p : Polynomial R} (hp : p ≠ 0) :
    IsUnit (R.subtype p.leadingCoeff) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  apply isUnit_iff_ne_zero.mpr
  intro he
  exact (leadingCoeff_ne_zero.mpr hp) (h.injective (he.trans (map_zero (base R)).symm))

theorem eval_all_via_minimal (h : Graph R) {x : K} {p : Polynomial R}
    (hp : p ≠ 0) (he : eval₂ (base R) x p = 0)
    (hm : ∀ q : Polynomial R, q ≠ 0 → eval₂ (base R) x q = 0 → p.natDegree ≤ q.natDegree)
    (hd : 0 < p.natDegree) {y : DualNumber K} (hy : eval₂ R.subtype y p = 0) :
    ∀ q : Polynomial R, eval₂ (base R) x q = 0 → eval₂ R.subtype y q = 0 := by
  intro q
  induction q using WellFounded.induction (measure (fun r : Polynomial R => r.natDegree)).wf with
  | h q ih =>
    intro hq
    by_cases hq' : q = 0
    · simp [hq']
    have hh := hm q hq' hq
    have hl := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hh (hd.trans_le hh)
    have hr := ih (p.cancelLeads q) hl (by simp [cancelLeads,eval₂_mul,he,hq])
    rw [cancelLeads,Nat.sub_eq_zero_of_le hh,pow_zero,mul_one,eval₂_sub,
      eval₂_mul,eval₂_mul,hy,mul_zero,sub_zero,eval₂_C] at hr
    exact (h.leading_unit hp).mul_right_eq_zero.mp hr

end Fuller.Algebraic
