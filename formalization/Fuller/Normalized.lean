module

public import Fuller.Commutation

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] [Algebra ℝ K] {n k r s : ℕ}

theorem d_smul (Z : Dir K) (c : K) (x : VecK K n) :
    variation (c • x) Z = c • variation x Z + Z c • x := by
  funext i
  simp only [variation_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Z.leibniz]
  rw [mul_comm (x i)]

theorem variation_const_zero (Z : Dir K) : variation (0 : VecK K n) Z = 0 :=
  variation_zero.mpr fun _ => Z.map_zero

namespace DataK
variable {a : DataK K n k} {D : Dir K} {W : VecK K n}

/-- Forget the costate and base point in the estimate on value arrays.
Only the array slots are counted here. -/
def arraysOnly (a : DataK K n k) : DataK K n k := ⟨0,0,a.b⟩

theorem arraysOnly_zero {Z : Dir K} :
    a.arraysOnly.low r Z = 0 ↔ ∀ j < r, dBlock (a.b j) Z = 0 := by
  rw [low_zero]
  simp only [arraysOnly,variation_const_zero,true_and]

/-- Keep the same base point when reparametrizing; its derivative is the velocity. -/
def withoutP (a : DataK K n k) : DataK K n k := ⟨a.q,0,a.b⟩

theorem withoutP_free (ht : a.missing s = 0) : a.withoutP.missing s = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← ht]
  unfold missing loss
  exact Nat.sub_le_sub_left (extra_mono (f := a.low s) (g := a.withoutP.low s) (fun Z hz =>
    low_zero _ |>.mpr ⟨(a.low_zero.mp hz).1,variation_const_zero _,(a.low_zero.mp hz).2.2⟩)
    (dBlock (a.b s))) _

theorem Advances.reparam (h : a.Advances s D W) (c : K) :
    a.withoutP.Advances s (c • D) (c • W) := by
  refine ⟨?_,fun j hj => ?_⟩
  · change variation a.q (c • D) = _
    rw [map_smul,h.position]
  · change dBlock (a.b j) (c • D) = contract (c • W) (a.b (j+1))
    rw [map_smul,h.array _ hj]
    funext i J
    simp only [Pi.smul_apply,contract_apply,Finset.smul_sum,smul_eq_mul,mul_smul]

/-- Reparametrize by a nonzero velocity component. Its normalized variation
vanishes, leaving strictly less than the field rank for value constraints. -/
theorem Advances.value_lt (h : a.Advances s D W) (hw : W ≠ 0) (ht : a.missing s = 0)
    (R : Submodule K (VecK K n)) (hW : W ∈ R)
    (hf : ∀ Z, dBlock (a.b 0) Z = 0 → variation W Z ∈ R) :
    a.arraysOnly.missing 0 < finrank K R := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  change W j ≠ 0 at hj
  let c := (W j)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hj
  have h1 : (c • W) j = 1 := inv_mul_cancel₀ hj
  have hb := (h.reparam c).telescope (Nat.zero_le s) (smul_ne_zero hc hw)
    (variation (c • W)) (withoutP_free ht) (by
      intro Z _ hz
      exact ⟨hz,by simp [withoutP,variation_const_zero]⟩)
  have hm : a.arraysOnly.missing 0 ≤ a.withoutP.missing 0 := by
    unfold missing loss
    apply Nat.sub_le_sub_left
    exact extra_mono (f := a.withoutP.low 0) (g := a.arraysOnly.low 0)
      (fun _ _ => arraysOnly_zero.mpr fun _ hj => (Nat.not_lt_zero _ hj).elim) _
  refine (hm.trans hb).trans_lt ?_
  let L := Submodule.map (variation (c • W)) (a.withoutP.low 1).ker
  have hl : L ≤ R := by
    rintro _ ⟨Z,hz,rfl⟩
    rw [d_smul]
    exact R.add_mem (R.smul_mem _ (hf Z (a.withoutP.low_succ.mp hz).2)) (R.smul_mem _ hW)
  by_contra! hn
  have he := Submodule.eq_of_le_of_finrank_le hl hn
  obtain ⟨Z,_,hz⟩ : W ∈ L := he.symm ▸ hW
  have he' := congrFun hz j
  rw [variation_apply,h1,Derivation.map_one_eq_zero] at he'
  exact hj he'.symm

end DataK
end Fuller.Algebraic
