module

public import Fuller.RateForm

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] [Algebra ℝ K] {n k s r : ℕ} (a : DataK K n k)

variable {a} {Z : Dir K}

theorem keep_field (h : a.low 2 Z = 0) {u : VecK K (k+1)} (hu : variation u Z = 0) :
    variation (a.F u) Z = 0 := by
  rw [derive_F,hu,map_zero,a.fixedF (a.low_succ.mp h).1,LinearMap.zero_apply,zero_add]

theorem keep_jac (h : a.low 2 Z = 0) {u : VecK K (k+1)} (hu : variation u Z = 0)
    {x : VecK K n} (hx : variation x Z = 0) : variation (a.J u x) Z = 0 := by
  rw [derive_J,hu,hx,a.fixedJ h]
  simp

theorem vary_next (h : a.low 2 Z = 0) {u t : VecK K (k+1)}
    (hu : variation u Z = 0) (ht : variation t Z = 0)
    {x : VecK K n} (hx : variation x Z = 0) :
    variation (jacsK (contract (a.F t) (a.b 2)) u x) Z =
      jacsK (contract (a.F t) (dBlock (a.b 2) Z)) u x := by
  rw [d_jacsK,dBlock_contract,keep_field h ht,hu,hx]
  simp [contract_zero]

theorem vary_velocity (h : a.low 2 Z = 0) {u z t : VecK K (k+1)}
    (hu : variation u Z = 0) (hz : variation z Z = 0) (ht : variation t Z = 0) :
    Z (a.velocityBracket u z t) =
      a.test u z (jacsK (contract (a.F t) (dBlock (a.b 2) Z))) := by
  have hu' := keep_field h hu
  have hz' := keep_field h hz
  have ht' := keep_field h ht
  have hs : variation (a.J z (a.F u) - a.J u (a.F z)) Z = 0 := by
    rw [d_sub,keep_jac h hz hu',keep_jac h hu hz',sub_zero]
  rw [velocityBracket_apply,map_add,map_neg,derive_P,derive_P,keep_jac h ht hs,a.fixedP h,
    d_sub,d_add,d_add,keep_jac h hz (keep_jac h hu ht'),keep_jac h hu (keep_jac h hz ht'),
    vary_next h hz ht hu',vary_next h hu ht hz']
  simp [test]

theorem vary_rate (h : a.low 2 Z = 0) {e w v : VecK K k}
    (he : variation e Z = 0) (hw : variation w Z = 0) (hv : variation v Z = 0) :
    Z (a.rate e w v) =
      a.test (aff w) (inc e) (jacsK (contract (a.W v) (dBlock (a.b 2) Z))) :=
  vary_velocity (u := aff w) (z := inc e) (t := aff v) h
    (by rw [d_aff,hw,map_zero]) (by rw [d_inc,he,map_zero]) (by rw [d_aff,hv,map_zero])

/-- Once the lower data are fixed, the residual becomes a linear functional
of the velocity. Its coefficient varies linearly with the top array. -/
def topRate (a : DataK K n k) (e w : VecK K k) :
    Block K n k 2 →ₗ[K] Dual K (VecK K n) where
  toFun B :=
    { toFun := fun x => a.test (aff w) (inc e) (jacsK (contract x B))
      map_add' x y := by rw [contract_sum,map_add,test_add]
      map_smul' c x := by rw [contract_scale,map_smul,test_smul]; rfl }
  map_add' B C := by apply LinearMap.ext; intro x; simp [test_add]
  map_smul' c B := by apply LinearMap.ext; intro x; simp [test_smul]

omit [Algebra ℝ K] in
theorem topRate_apply (e w : VecK K k) (B : Block K n k 2) (x : VecK K n) :
    a.topRate e w B x = a.test (aff w) (inc e) (jacsK (contract x B)) := rfl

theorem rate_constraint {e w v : VecK K k} (hr : a.rate e w v = 0)
    (he : ∀ Z, a.low 2 Z = 0 → variation e Z = 0)
    (hw : ∀ Z, a.low 2 Z = 0 → variation w Z = 0)
    (hv : ∀ Z, a.low 2 Z = 0 → variation v Z = 0)
    (Z : Dir K) (h : a.low 2 Z = 0) : a.topRate e w (dBlock (a.b 2) Z) (a.W v) = 0 := by
  rw [topRate_apply,← vary_rate h (he _ h) (hw _ h) (hv _ h),hr,map_zero]

end DataK
end Fuller.Algebraic
