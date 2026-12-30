module

public import Fuller.Directions
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open MvPolynomial
variable {ι : Type*}

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

theorem partial_degree (p : MvPolynomial ι ℝ) (i : ι) (hn : p.totalDegree ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  suffices h : (pderiv i p).totalDegree ≤ p.totalDegree - 1 by omega
  apply Finset.sup_le
  intro m hm
  have he := mem_support_iff.mp hm
  rw [coeff_pderiv] at he
  have h := le_totalDegree (p := p) (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index rfl] at h
  exact Nat.le_sub_one_of_lt h

theorem constant_of_partials {p : MvPolynomial ι ℝ} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  have hh : ∃ i, m i ≠ 0 := by
    by_contra! hn
    exact hm (Finsupp.ext hn)
  obtain ⟨i,hi⟩ := hh
  have hs : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have hh := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [h,tsub_add_cancel_of_le hs,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hh
  rw [coeff_C,ite_eq_right (Ne.symm hm)]
  exact (mul_eq_zero.mp hh.symm).resolve_right (by positivity)

omit [CharZero K] in
theorem regular_relation {x : ι → K} (h : ¬ AlgebraicIndependent ℝ x) :
    ∃ p : MvPolynomial ι ℝ, aeval x p = 0 ∧ ∃ i, aeval x (pderiv i p) ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  have he : ∃ n : ℕ, ∃ p : MvPolynomial ι ℝ, p.totalDegree = n ∧ aeval x p = 0 ∧ p ≠ 0 :=
    h.elim fun p hp => ⟨_,p,rfl,hp⟩
  obtain ⟨p,hp,hz,hn⟩ := Nat.find_spec he
  have hc : p ≠ C (p.coeff 0) := by
    intro h₀
    rw [h₀,aeval_C] at hz
    have h₁ := (algebraMap ℝ K).injective (hz.trans (map_zero _).symm)
    exact hn (h₀.trans (by rw [h₁,map_zero]))
  have hd : p.totalDegree ≠ 0 := fun h' => hc (totalDegree_eq_zero_iff_eq_C.mp h')
  have hi : ∃ i, pderiv i p ≠ 0 := by
    by_contra! h'
    exact hc (constant_of_partials h')
  obtain ⟨i,h'⟩ := hi
  refine ⟨p,hz,i,fun h₀ => ?_⟩
  exact (partial_degree p i hd).not_ge (hp.le.trans (Nat.find_min' he ⟨_,rfl,h₀,h'⟩))

omit [CharZero K] in
theorem direction_partial [DecidableEq ι] {x : ι → K} (D : Dir K) (i : ι)
    (h : ∀ j, D (x j) = if j = i then 1 else 0) (p : MvPolynomial ι ℝ) :
    D (aeval x p) = aeval x (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul,aeval_X,D.leibniz,h,hp,pderiv_mul,map_add,map_mul,map_mul,aeval_X]
    by_cases he : j = i
    · simp [he,add_comm,mul_comm]
    · simp [he,pderiv_X_of_ne he,smul_eq_mul,mul_comm]

omit [CharZero K] in
theorem independent_of_free {x : ι → K} (h : ∀ v : ι → K, ∃ D : Dir K, ∀ i, D (x i) = v i) :
    AlgebraicIndependent ℝ x := by
  classical
  by_contra hh
  obtain ⟨p,hz,i,hi⟩ := regular_relation hh
  obtain ⟨D,hD⟩ := h (fun j => if j = i then 1 else 0)
  exact hi ((direction_partial D i hD p).symm.trans (by rw [hz,map_zero]))

end Fuller.Algebraic
