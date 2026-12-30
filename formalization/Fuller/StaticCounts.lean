module

public import Fuller.StaticJac

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

variable {a} {v : VecK K k}

theorem stationary_range (hw : a.W v = 0) : a.F.range = a.C.range := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    refine ⟨side v z,?_⟩
    conv_rhs => rw [split_aff v z,map_add,map_smul,F_aff,hw,smul_zero,zero_add]
    rfl
  · rintro _ ⟨z,rfl⟩
    exact ⟨inc z,rfl⟩

theorem stationary_rk (hw : a.W v = 0) : rk a.F = rk a.C := by
  rw [rk,rk,stationary_range hw]

variable [Algebra ℝ K]

theorem FreeControlled.no_joint (h : a.FreeControlled v) (hp : a.P ≠ 0)
    (hv : a.Compat v) (hw : a.W v = 0) (ht : finrank K a.C.ker ≤ rk a.C)
    {z : VecK K k} (hz : z ∈ a.H.ker) (hC : a.C z = 0) : z = 0 := by
  by_contra hn
  let S := Submodule.map inc a.C.ker
  have hm : inc z ∈ S := ⟨z,hC,rfl⟩
  have he : ∀ Z, a.low 1 Z = 0 → variation (inc z) Z ∈ S := by
    intro Z hZ
    have hf := vary_relation (a := a) (δ := inc z) hC hZ
    rw [d_inc] at hf ⊢
    exact ⟨_,hf,rfl⟩
  have hr := h.stationary_rank hp hw (δ := inc z) hC (hv.radical hz) (by simpa) hm he
  rw [stationary_rk hw] at hr
  exact hr.not_ge ((Submodule.finrank_map_le _ _).trans ht)

theorem FreeControlled.small_nullity (h : a.FreeControlled v) (hp : a.P ≠ 0)
    (hv : a.Compat v) (hw : a.W v = 0) (ht : finrank K a.C.ker ≤ rk a.C) :
    a.nullity ≤ 1 := by
  by_contra! hd
  obtain ⟨z,hz,hn⟩ := nonzero_member (show 0 < finrank K a.H.ker by
    change 0 < a.nullity; omega)
  have he := hv.no_pair hp hd h hz
  rw [hw,Submodule.span_zero_singleton] at he
  exact hn (h.no_joint hp hv hw ht hz he)

theorem zero_C_loss (hw : a.W v = 0) (hr : rk a.C = 0) (hk : 1 ≤ k) :
    2*n ≤ a.missing 0 := by
  have hf := (stationary_rk hw).trans hr
  have he : a.F = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hf)
  have ht : a.b 0 = 0 := fieldsK.map_eq_zero_iff.mp he
  have hz : extra (a.low 0) (dBlock (a.b 0)) = 0 :=
    extra_zero fun D _ => dBlock_zero.mpr fun i J l => by rw [ht]; exact D.map_zero
  rw [missing,loss,hz,Nat.sub_zero,finrank_block]
  have h : Fintype.card (Sym (Fin n) 0) = 1 := Fintype.card_unique
  rw [h,one_mul]
  exact Nat.mul_le_mul_right n (by omega)

theorem cost_pair (a : DataK K n k) (v : VecK K k) :
    a.cost v 0 + a.cost v 1 + a.reserve v 2 =
      a.missing 0 + a.missing 1 + a.reserve v 0 := by
  have h : a.cost v 0 + a.reserve v 1 = a.missing 0 + a.reserve v 0 := a.cost_eq v 0
  have h' : a.cost v 1 + a.reserve v 2 = a.missing 1 + a.reserve v 1 := a.cost_eq v 1
  omega

theorem static_lower (hs : a.Switching) (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v = 0) :
    n + rk a.C + finrank K a.C.ker * (n - rk a.C - 1) ≤ a.missing 0 + a.missing 1 := by
  have h₀ : n + (finrank K a.C.ker * (n - rk a.C) + rk a.C) ≤ a.cost v 0 :=
    hs.static_value hp hw
  have h₁ := hv.static_jac hp hw
  have := hs.rank hp
  have := a.controlled_rank_add
  have := a.reserve_le v 0
  have := a.cost_pair v
  have h : (n - rk a.C) = n - rk a.C - 1 + 1 := by omega
  rw [h,Nat.mul_add,mul_one] at h₀
  omega

theorem static_initial (hs : a.Switching) (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v = 0)
    (hk : k+2 ≤ 2*n) : k + 1 + k%2 ≤ a.missing 0 + a.missing 1 := by
  have hr := hs.rank hp
  have := a.controlled_rank_add
  have h := static_lower hs hv hp hw
  by_cases he : n - rk a.C = 1
  · omega
  · have ht : finrank K a.C.ker ≤ finrank K a.C.ker * (n - rk a.C - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

end DataK
end Fuller.Algebraic
