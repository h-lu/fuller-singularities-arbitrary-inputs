module

public import Fuller.OrbitParameters

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

/-- First-jet variations sent to the covectors Pᵢ δA. -/
def orbitJac (v : VecK K k) (m : ℕ) : Block K n k 1 →ₗ[K] (Fin m → Dual K (VecK K n)) where
  toFun B j := (a.iter v j.val).comp (jacsK B (aff v))
  map_add' B D := by funext i; apply LinearMap.ext; intro x; simp
  map_smul' c B := by funext i; apply LinearMap.ext; intro x; simp

variable {a} {v : VecK K k} {b : ℕ}

theorem orbitJac_onto (h : Function.Surjective (rows (a.iter v) b)) :
    Function.Surjective (a.orbitJac v b) := by
  obtain ⟨i,hi⟩ := (rows (a.iter v) b).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  intro L
  let T := i.comp (LinearMap.pi L)
  refine ⟨jacsK.symm (assemble v T 0),funext fun j => LinearMap.ext fun x => ?_⟩
  change a.iter v j.val (jacsK (jacsK.symm (assemble v T 0)) (aff v) x) = L j x
  rw [LinearEquiv.apply_symm_apply,assemble_aff]
  exact congrFun (DFunLike.congr_fun hi (LinearMap.pi L x)) j

theorem orbit_difference_bound (hr : 1 ≤ rk a.C) (c : VecK K (b+1)) :
    n - 1 ≤ finrank K (Fin (b+1) → Dual K (VecK K n)) -
      finrank K (Orbit.differences a.C.range (a.iter v) c (a.A v)).range := by
  let : FiniteDimensional K a.C.range.dualAnnihilator :=
    FiniteDimensional.finiteDimensional_submodule _
  let : FiniteDimensional K (Orbit.Params a.C.range b) := by
    unfold Orbit.Params
    infer_instance
  have h := LinearMap.finrank_range_le (Orbit.differences a.C.range (a.iter v) c (a.A v))
  rw [Orbit.count] at h
  rw [finrank_pi_fintype]
  simp only [finrank_dual,finrank_pi,Fintype.card_fin,Finset.sum_const,
    Finset.card_univ,smul_eq_mul]
  have hb : rk a.C ≤ n := (rk_le _).trans_eq (by simp [VecK])
  have hh := Nat.mul_le_mul_left b (show n - finrank K a.C.range + 1 ≤ n by
    unfold rk at hr hb
    omega)
  rw [Nat.mul_add,mul_one] at hh
  rw [Nat.add_mul,one_mul]
  omega

variable [Algebra ℝ K] {D : Dir K}

theorem Motion.orbit_constraint (h : a.Motion s D v) (hs : 2 ≤ s) (hw : a.W v = 0)
    (ht : finrank K a.C.ker = 0) (ha : a.Switching) (c : VecK K (b+1))
    (hc : a.iter v (b+1) = ∑ i : Fin (b+1), c i • a.iter v i.val)
    (Z : Dir K) (hz : ((a.low 1).prod (variation v)) Z = 0) :
    a.orbitJac v (b+1) (dBlock (a.b 1) Z) ∈
      (Orbit.differences a.C.range (a.iter v) c (a.A v)).range := by
  have hh : a.low 1 Z = 0 ∧ variation v Z = 0 := by simpa using hz
  exact Orbit.differences_mem _ _ _ Z (a.A v) (a.dJ Z (aff v)) hc
    ((a.iter_zero v Z).trans (a.fixedP hh.1)) (fun j => h.iter_vary hs hw ht ha j hh.1)
    (iter_delta hh.2)

theorem Motion.unique_loss (h : a.Motion s D v) (hs : 2 ≤ s) (hw : a.W v = 0)
    (ht : finrank K a.C.ker = 0) (ha : a.Switching) (hp : a.P ≠ 0) (hk : 1 ≤ k) :
    n-1 ≤ a.cost v 1 ∧ (a.cost v 1 ≤ n-1 → a.FreeControlled v) := by
  obtain ⟨b,c,hb,hc⟩ := first_dependence (a.iter v) hp
  have ht' := a.controlled_rank_add
  have hd := orbit_difference_bound (a := a) (v := v) (by omega) c
  have hf := h.orbit_constraint hs hw ht ha c hc
  have hu := orbitJac_onto hb
  refine ⟨hd.trans (loss_map _ hu hf),?_⟩
  intro hm L _
  let T := assemble v (0 : MatK K n) L
  have hz : a.orbitJac v (b+1) (jacsK.symm T) = 0 := by
    funext j
    apply LinearMap.ext
    intro x
    change a.iter v j.val (jacsK (jacsK.symm T) (aff v) x) = 0
    simp [T]
  have hmem : a.orbitJac v (b+1) (jacsK.symm T) ∈
      (Orbit.differences a.C.range (a.iter v) c (a.A v)).range := hz.symm ▸ Submodule.zero_mem _
  obtain ⟨Z,hZ,hZ'⟩ := realize_map _ hu hf (hm.trans hd) hmem
  exact ⟨Z,congrArg Prod.fst hZ,(congrArg jacsK hZ').trans (jacsK.apply_symm_apply T)⟩

/-- At the putative codimension below 2n, stationarity forces equality
in the dimension counts, including the uniquely determined control case. -/
theorem Motion.static_equality (h : a.Motion s D v) (hs : 2 ≤ s) (hw : a.W v = 0)
    (ha : a.Switching) (hp : a.P ≠ 0) (hv : a.Compat v) (hk : 1 ≤ k) (hk' : k+2 ≤ 2*n)
    (hm : a.missing 0 + a.missing 1 + a.missing 2 < 2*n) :
    a.StaticEquality v := by
  by_cases ht : finrank K a.C.ker = 0
  · obtain ⟨hl,hf⟩ := h.unique_loss hs hw ht ha hp hk
    exact injective_equality ha hp hw ht hm hl hf
  exact noninjective_equality ha hv hp hw hk hk' (Nat.pos_of_ne_zero ht) hm

end DataK
end Fuller.Algebraic
