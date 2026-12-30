module

public import Fuller.RealCoordinates
public import Fuller.Size

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

abbrev JLabel (n k r : ℕ) := Fin n ⊕ (Fin (k+1) × Index n r × Fin n)
abbrev LLabel (n k r : ℕ) := JLabel n k r ⊕ Fin n

def jetLinear : Jet n k r ≃ₗ[ℝ] (JLabel n k r → ℝ) where
  toFun X := Sum.elim (realVec X.1) (fun p => realVec (X.2 p.1 p.2.1) p.2.2)
  invFun y := (realVec.symm (fun j => y (.inl j)),
    fun i J => realVec.symm (fun l => y (.inr (i,J,l))))
  left_inv _ := rfl
  right_inv y := by funext j; cases j <;> rfl
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

def liftLinear : Lift n k r ≃ₗ[ℝ] (LLabel n k r → ℝ) where
  toFun X := Sum.elim (jetLinear X.1) (realCov X.2)
  invFun y := (jetLinear.symm (fun j => y (.inl j)),realCov.symm (fun i => y (.inr i)))
  left_inv X := Prod.ext (jetLinear.symm_apply_apply _) (realCov.symm_apply_apply _)
  right_inv y := by
    funext j
    cases j with
    | inl j => exact congrFun (jetLinear.apply_symm_apply (fun j => y (.inl j))) j
    | inr i => exact congrFun (realCov.apply_symm_apply (fun i => y (.inr i))) i
  map_add' _ _ := by funext j; cases j <;> simp
  map_smul' _ _ := by funext j; cases j <;> simp

def jetCoord : Jet n k r ≃L[ℝ] (JLabel n k r → ℝ) := jetLinear.toContinuousLinearEquiv
def liftCoord : Lift n k r ≃L[ℝ] (LLabel n k r → ℝ) := liftLinear.toContinuousLinearEquiv

def label (h : s < r+1) (i : Fin (k+1)) (J : Sym (Fin n) s) (l : Fin n) :
    LLabel n k r := .inl (.inr (i,⟨⟨s,h⟩,J⟩,l))

theorem lift_b (X : Lift n k r) (h : s < r+1) (i : Fin (k+1)) (J : Sym (Fin n) s) (l : Fin n) :
    liftCoord X (label h i J l) = (data X).b s i J l := by
  rw [data_b _ h]
  rfl

theorem array_slots (n k r : ℕ) : finrank ℝ (Arrays n k r) = slots n k (r+1) := by
  rw [finrank_pi_fintype]
  simp_rw [finrank_pi_fintype ℝ (M := fun _ : Index n r => E n)]
  have he : finrank ℝ (E n) = n := by simp [E]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    Index,Fintype.card_sigma]
  rw [slots,← Fin.sum_univ_eq_sum_range (fun j => (k+1) * (Fintype.card (Sym (Fin n) j) * n))]
  rw [Finset.sum_mul,Finset.mul_sum]

end Fuller.Algebraic
