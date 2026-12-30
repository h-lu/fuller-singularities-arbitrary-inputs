module

public import Fuller.Rank
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Sym.Basic

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] {n k r : ℕ}

abbrev VecK (K : Type) (n : ℕ) := Fin n → K
abbrev Block (K : Type) (n k r : ℕ) :=
  Fin (k + 1) → Sym (Fin n) r → VecK K n

/-- Differentiate a symmetric array once along W. -/
def contract (W : VecK K n) : Block K n k (r+1) →ₗ[K] Block K n k r where
  toFun A i J := ∑ l, W l • A i (Sym.cons l J)
  map_add' A B := by ext; simp [smul_add,Finset.sum_add_distrib,Finset.sum_apply]
  map_smul' a A := by ext; simp [Finset.sum_apply,mul_left_comm,Finset.mul_sum]

theorem contract_apply (W : VecK K n) (A : Block K n k (r+1)) (i) (J) :
    contract W A i J = ∑ l, W l • A i (Sym.cons l J) := rfl

theorem contract_zero (A : Block K n k (r+1)) : contract 0 A = 0 := by
  funext i J
  simp [contract_apply]

/-- Triangular solution. At step m+1 the entries with m+1 copies of a
nonzero pivot are modified. All equations solved at earlier steps persist. -/
theorem solve_slice (W : VecK K n) (a : Fin n) (ha : W a ≠ 0)
    (b : Sym (Fin n) r → VecK K n) (m : ℕ) :
    ∃ T : Sym (Fin n) (r+1) → VecK K n, ∀ J : Sym (Fin n) r,
      J.toMultiset.count a < m → (∑ l, W l • T (Sym.cons l J)) = b J := by
  induction m with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨T,hT⟩ := ih
    let R (J : Sym (Fin n) r) := ∑ l ∈ Finset.univ.erase a, W l • T (Sym.cons l J)
    let S (I : Sym (Fin n) (r+1)) :=
      if I.toMultiset.count a = m + 1 then
        if h : a ∈ I then (W a)⁻¹ • (b (I.erase a h) - R (I.erase a h)) else 0
      else T I
    refine ⟨S,fun J hJ => ?_⟩
    have hR : ∑ l ∈ Finset.univ.erase a, W l • S (Sym.cons l J) = R J := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hn : a ≠ l := (Finset.mem_erase.mp hl).1.symm
      have hne : (Sym.cons l J).toMultiset.count a ≠ m+1 := by
        change (l ::ₘ J.toMultiset).count a ≠ m + 1
        rw [Multiset.count_cons,ite_eq_right hn]
        omega
      simp only [S,ite_eq_right hne]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),hR]
    have he : (Sym.cons a J).toMultiset.count a = J.toMultiset.count a + 1 :=
      Multiset.count_cons_self _ _
    by_cases hh : J.toMultiset.count a = m
    · simp only [S,he,hh,ite_true,Sym.mem_cons_self,dite_true,Sym.erase_cons_head]
      rw [smul_inv_smul₀ ha,sub_add_cancel]
    · rw [show S (Sym.cons a J) = T (Sym.cons a J) by
        unfold S; rw [ite_eq_right (by omega)]]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ a)).trans (hT J (by omega))

theorem contract_surjective (W : VecK K n) (h : W ≠ 0) :
    Function.Surjective (contract (k := k) (r := r) W) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  intro B
  choose T hT using fun i => solve_slice W a ha (B i) (r+1)
  refine ⟨T,funext fun i => funext fun J => hT i J ?_⟩
  exact Nat.lt_succ_of_le ((Multiset.count_le_card a _).trans_eq J.property)

end Fuller.Algebraic
