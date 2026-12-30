module

public import Fuller.MovingRank

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

def Switching : Prop := ∀ z, a.P (a.C z) = 0

def switchMap : Block K n k 0 →ₗ[K] Dual K (VecK K k) where
  toFun B := a.P.comp ((fieldsK B).comp inc)
  map_add' B C := by apply LinearMap.ext; intro z; simp
  map_smul' c B := by apply LinearMap.ext; intro z; simp

variable {a}

theorem switchMap_rank (hp : a.P ≠ 0) : rk a.switchMap = k := by
  have hs : Function.Surjective a.switchMap := by
    intro φ
    obtain ⟨M,hM⟩ := through_dual a.P hp φ
    refine ⟨fieldsK.symm (assemble 0 0 M),LinearMap.ext fun z => ?_⟩
    change a.P (fieldsK (fieldsK.symm (assemble 0 0 M)) (inc z)) = _
    rw [LinearEquiv.apply_symm_apply,assemble_inc,hM]
  rw [rk_surj hs,finrank_dual,finrank_pi,Fintype.card_fin]

theorem Switching.range (hs : a.Switching) : a.C.range ≤ a.P.ker := by
  rintro _ ⟨z,rfl⟩
  exact hs z

theorem Switching.rank (hs : a.Switching) (hp : a.P ≠ 0) : rk a.C < n := by
  have he := a.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hp),
    finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at he
  have hb : rk a.C ≤ finrank K a.P.ker := Submodule.finrank_mono hs.range
  omega

variable [Algebra ℝ K]

theorem Switching.derivative (hs : a.Switching) (Z : Dir K) (z) :
    a.P (a.dF Z (inc z)) + a.dP Z (a.C z) = 0 := by
  have he := a.derive_P Z (a.C z)
  rw [hs,map_zero,derive_C,map_add,hs,add_zero] at he
  exact he.symm

theorem Switching.constraint (hs : a.Switching) (Z : Dir K) (hz : a.low 0 Z = 0) :
    a.switchMap (dBlock (a.b 0) Z) = 0 := by
  apply LinearMap.ext
  intro z
  have he := hs.derivative Z z
  rw [a.fixedP hz,LinearMap.zero_apply,add_zero] at he
  exact he

theorem Switching.value_loss (hs : a.Switching) (hp : a.P ≠ 0) : k ≤ a.missing 0 := by
  exact (switchMap_rank hp).symm.trans_le (loss_constraint _ hs.constraint)

theorem Switching.realize (hs : a.Switching) (hp : a.P ≠ 0) (hm : a.missing 0 ≤ k)
    {T : FieldK K n k} (ht : ∀ z, a.P (T (inc z)) = 0) :
    ∃ Z : Dir K, a.low 0 Z = 0 ∧ a.dF Z = T := by
  have hm' := hm.trans_eq (switchMap_rank hp).symm
  have hz : a.switchMap (fieldsK.symm T) = 0 := by
    apply LinearMap.ext
    intro z
    change a.P (fieldsK (fieldsK.symm T) (inc z)) = 0
    rw [LinearEquiv.apply_symm_apply,ht]
  obtain ⟨Z,hZ,hZ'⟩ := realize_constraint _ hs.constraint hm' hz
  exact ⟨Z,hZ,(congrArg fieldsK hZ').trans (fieldsK.apply_symm_apply T)⟩

theorem Switching.extra_value (hs : a.Switching) (hp : a.P ≠ 0)
    (hr : rk a.F < n) (hd : 0 < finrank K a.F.ker) : k+1 ≤ a.missing 0 := by
  by_contra! hm
  obtain ⟨u,hu,hn⟩ := nonzero_member hd
  obtain ⟨β,hβ⟩ := one_at (K := K) hn
  have hl : a.P.ker ≤ a.F.range := by
    intro x hx
    change a.P x = 0 at hx
    obtain ⟨Z,_,hZ⟩ := hs.realize hp (by omega) (T := β.smulRight x) (by simp [hx])
    have he := kernel_movement (D := Z) (u := u) (a := a) hu
    simpa [hZ,hβ] using he
  have hpr := a.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hp),
    finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at hpr
  have hf : a.P.ker = a.F.range := Submodule.eq_of_le_of_finrank_le hl (by
    unfold rk at hr
    omega)
  have ha (z) : a.P (a.F z) = 0 :=
    show a.F z ∈ a.P.ker by rw [hf]; exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := LinearMap.surjective_iff_ne_zero.mpr hp 1
  obtain ⟨Z,hZ,hZ'⟩ := hs.realize hp (by omega)
    (T := assemble (0 : VecK K k) x 0) (by simp)
  have he := a.derive_P Z (a.F (aff 0))
  rw [ha,map_zero,derive_F,map_add,ha,hZ',assemble_aff,hx,a.fixedP hZ] at he
  simp at he

end DataK
end Fuller.Algebraic
