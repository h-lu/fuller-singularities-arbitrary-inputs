module

public import Fuller.Gamma
public import Fuller.Interpolation

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

def compatibilityMap (v : VecK K k) : Block K n k 1 →ₗ[K] Dual K a.H.ker where
  toFun B :=
    { toFun := fun z => a.test (aff v) (inc z.val) (jacsK B)
      map_add' := by intros; simp [test]; abel
      map_smul' := by intros; simp [test,mul_sub] }
  map_add' B C := by apply LinearMap.ext; intro z; simp [a.test_add]
  map_smul' c B := by apply LinearMap.ext; intro z; simp [a.test_smul]

theorem compatibility_apply (v : VecK K k) (B : Block K n k 1) (z : a.H.ker) :
    a.compatibilityMap v B z = a.test (aff v) (inc z.val) (jacsK B) := rfl

variable {a} {v z : VecK K k}

theorem realize_test (hp : a.P ≠ 0) (hw : a.W v ≠ 0) (φ : Dual K (VecK K k)) :
    ∃ T : JacK K n k, ∀ z, a.test (aff v) (inc z) T = φ z := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_iff_ne_zero.mpr hp 1
  obtain ⟨L,hL⟩ := choose_apply (K := K) hw x
  refine ⟨assemble v 0 (φ.smulRight L),fun z => ?_⟩
  simp [test,F_aff,hL,hx]

theorem compatibility_rank (hp : a.P ≠ 0) (hw : a.W v ≠ 0) :
    rk (a.compatibilityMap v) = a.nullity := by
  rw [nullity,← finrank_dual]
  apply rk_surj
  intro f
  obtain ⟨φ,hφ⟩ := f.exists_extend
  obtain ⟨T,hT⟩ := realize_test hp hw φ
  refine ⟨jacsK.symm T,LinearMap.ext fun z => ?_⟩
  rw [compatibility_apply,LinearEquiv.apply_symm_apply,hT]
  exact DFunLike.congr_fun hφ z

variable [Algebra ℝ K]

theorem Compat.constraint (hv : a.Compat v) (Z : Dir K) (hz : a.low 1 Z = 0) :
    a.compatibilityMap v (dBlock (a.b 1) Z) = 0 :=
  LinearMap.ext fun z => hv.test z.2 hz

theorem Compat.first_loss (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v ≠ 0) :
    a.nullity ≤ a.missing 1 := by
  rw [← compatibility_rank hp hw]
  exact loss_constraint _ hv.constraint

theorem Compat.realize (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v ≠ 0)
    (hm : a.missing 1 ≤ a.nullity) {T : JacK K n k}
    (hc : ∀ z ∈ a.H.ker, a.test (aff v) (inc z) T = 0) :
    ∃ Z : Dir K, a.low 1 Z = 0 ∧ a.dJ Z = T := by
  rw [← compatibility_rank hp hw] at hm
  have hz : a.compatibilityMap v (jacsK.symm T) = 0 := by
    apply LinearMap.ext
    intro z
    rw [compatibility_apply,LinearEquiv.apply_symm_apply,hc _ z.2]
    rfl
  obtain ⟨Z,hZ,hZ'⟩ := realize_constraint _ hv.constraint hm hz
  exact ⟨Z,hZ,(congrArg jacsK hZ').trans (jacsK.apply_symm_apply T)⟩

theorem Compat.controlled (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v ≠ 0)
    (hm : a.missing 1 ≤ a.nullity) (L : VecK K k →ₗ[K] MatK K n)
    (hL : ∀ z, L z (a.W v) = 0) :
    ∃ Z : Dir K, a.low 1 Z = 0 ∧ a.dJ Z = assemble v 0 L := by
  apply hv.realize hp hw hm
  intro z _
  simp [DataK.test,F_aff,hL]

end DataK
end Fuller.Algebraic
