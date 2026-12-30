module

public import Fuller.StaticValue

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

def staticJac (v : VecK K k) : Block K n k 1 →ₗ[K] Dual K a.C.range where
  toFun B := (a.P.comp (jacsK B (aff v))).comp a.C.range.subtype
  map_add' B D := by apply LinearMap.ext; intro y; simp
  map_smul' c B := by apply LinearMap.ext; intro y; simp

variable {a} {v : VecK K k}

theorem staticJac_rank (hp : a.P ≠ 0) (v : VecK K k) : rk (a.staticJac v) = rk a.C := by
  have hs : Function.Surjective (a.staticJac v) := by
    intro φ
    obtain ⟨χ,hχ⟩ := φ.exists_extend
    obtain ⟨L,hL⟩ := through_dual a.P hp χ
    refine ⟨jacsK.symm (assemble v L 0),LinearMap.ext fun y => ?_⟩
    change a.P (jacsK (jacsK.symm (assemble v L 0)) (aff v) y.val) = φ y
    rw [LinearEquiv.apply_symm_apply,assemble_aff,hL]
    exact DFunLike.congr_fun hχ y
  rw [rk_surj hs,finrank_dual]; rfl

variable [Algebra ℝ K]

def reserve (a : DataK K n k) (v : VecK K k) (r : ℕ) := extra (a.low r) (variation v)
def cost (a : DataK K n k) (v : VecK K k) (r : ℕ) :=
  loss ((a.low r).prod (variation v)) (dBlock (a.b r))

theorem reserve_le (a : DataK K n k) (v : VecK K k) (r : ℕ) : a.reserve v r ≤ k :=
  (extra_le _ _).trans_eq (by simp)

theorem cost_eq (a : DataK K n k) (v : VecK K k) (r : ℕ) :
    a.cost v r + a.reserve v (r+1) = a.missing r + a.reserve v r := by
  have he := loss_swap (a.low r) (dBlock (a.b r)) (variation v)
  have hh : extra ((a.low r).prod (dBlock (a.b r))) (variation v) =
      a.reserve v (r+1) := extra_congr (fun Z => by simp [a.low_succ]) _
  rw [hh] at he
  exact he

theorem Compat.jac_constraint (hv : a.Compat v) (hw : a.W v = 0) (D : Dir K)
    (h : ((a.low 1).prod (variation v)) D = 0) : a.staticJac v (dBlock (a.b 1) D) = 0 := by
  have h' : a.low 1 D = 0 ∧ variation v D = 0 := by simpa using h
  apply LinearMap.ext
  rintro ⟨_,z,rfl⟩
  have he := hv.test_full h'.1 z
  simp [h'.2,DataK.test,F_aff,F_inc,hw] at he
  exact he

theorem Compat.static_jac (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v = 0) :
    rk a.C ≤ a.cost v 1 := by
  rw [← staticJac_rank hp v]
  exact loss_constraint _ (hv.jac_constraint hw)

theorem Compat.static_controlled (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v = 0)
    (he : a.cost v 1 ≤ rk a.C) : a.FreeControlled v := by
  intro L _
  let T := assemble v (0 : MatK K n) L
  have hc : a.staticJac v (jacsK.symm T) = 0 := by
    apply LinearMap.ext
    intro y
    change a.P (jacsK (jacsK.symm T) (aff v) y.val) = 0
    simp [T]
  rw [← staticJac_rank hp v] at he
  obtain ⟨Z,hz,hZ⟩ := realize_constraint _ (hv.jac_constraint hw) he hc
  exact ⟨Z,congrArg Prod.fst hz,(congrArg jacsK hZ).trans (jacsK.apply_symm_apply T)⟩

theorem reserve_sphere [CharZero K] (hu : OnSphere v) (a : DataK K n k) : a.reserve v 0 < k := by
  by_contra! hn
  have he : finrank K (Submodule.map (variation v) (a.low 0).ker) = finrank K (VecK K k) := by
    rw [finrank_pi,Fintype.card_fin]
    exact le_antisymm (a.reserve_le v 0) hn
  have hm : v ∈ Submodule.map (variation v) (a.low 0).ker := by
    rw [Submodule.eq_top_of_finrank_eq he]
    exact Submodule.mem_top
  obtain ⟨Z,_,hZ⟩ := hm
  exact hu.not_radial Z hZ

end DataK
end Fuller.Algebraic
