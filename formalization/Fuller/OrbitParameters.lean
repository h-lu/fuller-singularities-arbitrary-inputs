module

public import Fuller.Orbit

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace Orbit
variable {K : Type} [Field K] {n b : ℕ}

abbrev Params (R : Submodule K (VecK K n)) (b : ℕ) :=
  (Fin b → R.dualAnnihilator) × VecK K (b+1)

variable (R : Submodule K (VecK K n)) (p : ℕ → Dual K (VecK K n)) (c : VecK K (b+1))

theorem count (b : ℕ) :
    finrank K (Params R b) = b * (n - finrank K R) + (b+1) := by
  let : Free K R.dualAnnihilator := Free.of_divisionRing K ↥R.dualAnnihilator
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  rw [finrank_pi,Fintype.card_fin] at h
  rw [finrank_prod,finrank_pi_fintype,finrank_pi,Fintype.card_fin]
  simp [show finrank K R.dualAnnihilator = n - finrank K R by omega]

/-- The variable part of the first b+1 covectors. The initial one is fixed. -/
def earlier (j : Fin (b+1)) : Params R b →ₗ[K] Dual K (VecK K n) :=
  Fin.cases 0 (fun i => R.dualAnnihilator.subtype.comp
    ((LinearMap.proj i).comp (LinearMap.fst K _ _))) j

def latest : Params R b →ₗ[K] Dual K (VecK K n) where
  toFun y := ∑ i, (c i • earlier R i y + y.2 i • p i.val)
  map_add' x y := by
    simp only [map_add,Prod.snd_add,Pi.add_apply,smul_add,add_smul,Finset.sum_add_distrib]
    abel
  map_smul' a x := by
    simp only [map_smul,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_smul,
      RingHom.id_apply,Finset.smul_sum,smul_add]
    exact Finset.sum_congr rfl fun i _ => congrArg (· + _) (smul_comm _ _ _)

def later (j : Fin (b+1)) : Params R b →ₗ[K] Dual K (VecK K n) :=
  Fin.lastCases (latest R p c) (fun i => earlier R i.succ) j

/-- Reconstruct the tuple Pⱼ δA from the varied covectors and the b+1
varied recurrence coefficients. -/
def differences (A : MatK K n) :
    Params R b →ₗ[K] (Fin (b+1) → Dual K (VecK K n)) where
  toFun y j := later R p c j y - (earlier R j y).comp A
  map_add' x y := by
    funext j
    apply LinearMap.ext
    intro u
    simp; abel
  map_smul' a x := by
    funext j
    apply LinearMap.ext
    intro u
    simp [mul_sub]

variable [Algebra ℝ K] (Z : Dir K)

theorem differences_mem (A B : MatK K n)
    (hp : p (b+1) = ∑ i : Fin (b+1), c i • p i.val)
    (h₀ : dForm Z (p 0) = 0) (h : ∀ j, dForm Z (p j) ∈ R.dualAnnihilator)
    (he : ∀ j x, dForm Z (p (j+1)) x = p j (B x) + dForm Z (p j) (A x)) :
    (fun j : Fin (b+1) => (p j.val).comp B) ∈ (differences R p c A).range := by
  let y : Params R b := (fun i => ⟨_,h (i.val+1)⟩, variation c Z)
  have he₀ (i : Fin (b+1)) : earlier R i y = dForm Z (p i.val) := by
    cases i using Fin.cases with
    | zero => exact h₀.symm
    | succ j => rfl
  have he₁ (i : Fin (b+1)) : later R p c i y = dForm Z (p (i.val+1)) := by
    cases i using Fin.lastCases with
    | last =>
      rw [later,Fin.lastCases_last,Fin.val_last]
      rw [derive_dependence p c hp Z]
      change ∑ i, (c i • earlier R i y + y.2 i • p i.val) = _
      simp_rw [he₀]
      rfl
    | cast j =>
      rw [later,Fin.lastCases_castSucc]
      exact he₀ j.succ
  refine ⟨y,funext fun i => LinearMap.ext fun x => ?_⟩
  change later R p c i y x - earlier R i y (A x) = p i.val (B x)
  rw [he₁,he₀,he,add_sub_cancel_right]

end Orbit
end Fuller.Algebraic
