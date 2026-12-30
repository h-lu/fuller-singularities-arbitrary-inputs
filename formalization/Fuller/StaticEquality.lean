module

public import Fuller.StaticCounts

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] [Algebra ℝ K] {n k s r : ℕ} (a : DataK K n k)

structure StaticEquality (v : VecK K k) : Prop where
  full : a.reserve v 0 = k
  controlled : a.FreeControlled v
  small : finrank K a.C.ker ≤ rk a.C
  second : a.missing 2 = 0

variable {a} {v : VecK K k}

theorem noninjective_equality (hs : a.Switching) (hv : a.Compat v) (hp : a.P ≠ 0)
    (hw : a.W v = 0) (hk : 1 ≤ k) (hk' : k+2 ≤ 2*n) (ht : 0 < finrank K a.C.ker)
    (hm : a.missing 0 + a.missing 1 + a.missing 2 < 2*n) : a.StaticEquality v := by
  have hr : 0 < rk a.C := by
    by_contra! he
    have := zero_C_loss hw (Nat.eq_zero_of_le_zero he) hk
    omega
  have h₀ : n + (finrank K a.C.ker * (n - rk a.C) + rk a.C) ≤ a.cost v 0 :=
    hs.static_value hp hw
  have h₁ := hv.static_jac hp hw
  have h := hs.rank hp
  have := a.controlled_rank_add
  have := a.reserve_le v 0
  have := a.cost_pair v
  have he : finrank K a.C.ker * (n - rk a.C) =
      finrank K a.C.ker + (n - rk a.C - 1) +
      (finrank K a.C.ker - 1) * (n - rk a.C - 1) := by
    rw [Nat.sub_mul,one_mul]
    have hb : (n - rk a.C) = (n - rk a.C - 1) + 1 := by omega
    have ht' := congrArg (finrank K a.C.ker * ·) hb
    rw [Nat.mul_add,mul_one] at ht'
    have := Nat.le_mul_of_pos_left (n - rk a.C - 1) ht
    omega
  refine ⟨by omega,hv.static_controlled hp hw (by omega),?_,by omega⟩
  have hq : (finrank K a.C.ker - 1) * (n - rk a.C - 1) = 0 := by omega
  rcases mul_eq_zero.mp hq with hh|hh <;> omega

theorem injective_equality (hs : a.Switching) (hp : a.P ≠ 0) (hw : a.W v = 0)
    (ht : finrank K a.C.ker = 0)
    (hm : a.missing 0 + a.missing 1 + a.missing 2 < 2*n)
    (hc : n - 1 ≤ a.cost v 1) (hf : a.cost v 1 ≤ n - 1 → a.FreeControlled v) :
    a.StaticEquality v := by
  have h₀ : n + (finrank K a.C.ker * (n - rk a.C) + rk a.C) ≤ a.cost v 0 :=
    hs.static_value hp hw
  have := a.controlled_rank_add
  have := a.reserve_le v 0
  have := a.cost_pair v
  exact ⟨by omega,hf (by omega),by omega,by omega⟩

end DataK
end Fuller.Algebraic
