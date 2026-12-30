module

public import Fuller.FirstLoss

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] {n k : ℕ}

def OnSphere (v : VecK K k) : Prop := row v v = 1

theorem OnSphere.ne_zero {v : VecK K k} (h : OnSphere v) : v ≠ 0 := by
  intro hz
  rw [OnSphere,hz,map_zero] at h
  exact zero_ne_one h

theorem OnSphere.tangent [Algebra ℝ K] [CharZero K] {v : VecK K k}
    (h : OnSphere v) (Z : Dir K) : row v (variation v Z) = 0 := by
  have he := d_row Z v v
  rw [show row v v = 1 from h,Derivation.map_one_eq_zero,row_symm (variation v Z),← two_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left two_ne_zero

theorem OnSphere.not_radial [Algebra ℝ K] [CharZero K] {v : VecK K k}
    (h : OnSphere v) (Z : Dir K) (he : variation v Z = v) : False := by
  have ht := h.tangent Z
  rw [he,show row v v = 1 from h] at ht
  exact one_ne_zero ht

theorem row_pos [LinearOrder K] [IsStrictOrderedRing K] {x : VecK K k}
    (h : row x x = 0) : x = 0 := by
  rw [row_apply,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))] at h
  exact funext fun i => mul_self_eq_zero.mp (h i (Finset.mem_univ _))

namespace DataK
variable (a : DataK K n k)

/-- Orthogonal solution of the compatibility equation. -/
structure Center (w : VecK K k) : Prop where
  compat : a.Compat w
  orthogonal : ∀ z ∈ a.H.ker, row w z = 0

variable {a} {w v e : VecK K k}

theorem nullity_zero (h : a.nullity = 0) (hv : a.Compat v) (hw : a.Compat w) :
    v = w := sub_eq_zero.mp (subspace_zero h (hv.sub hw))

theorem nullity_one (h : a.nullity = 1) (he : OnSphere e) (hz : e ∈ a.H.ker)
    (hv : v ∈ a.H.ker) : ∃ c : K, c • e = v := by
  rw [eq_span_singleton_of_mem_of_finrank_eq_one h hz he.ne_zero] at hv
  exact Submodule.mem_span_singleton.mp hv

variable [Algebra ℝ K] {Z : Dir K}

theorem Center.fixed [LinearOrder K] [IsStrictOrderedRing K] (hc : a.Center w)
    (h : a.low 2 Z = 0) : variation w Z = 0 := by
  have hw := hc.compat.free h
  have he := d_row Z w (variation w Z)
  rw [hc.orthogonal _ hw,hc.orthogonal _ (kernel_fixed hw h),map_zero,zero_add] at he
  exact row_pos he.symm

variable [CharZero K]

theorem fixed_axis (hd : a.nullity = 1) (he : OnSphere e) (hz : e ∈ a.H.ker)
    (h : a.low 2 Z = 0) : variation e Z = 0 := by
  obtain ⟨c,hc⟩ := nullity_one hd he hz (kernel_fixed hz h)
  have ht := he.tangent Z
  rw [← hc,map_smul,show row e e = 1 from he,smul_eq_mul,mul_one] at ht
  rw [← hc,ht,zero_smul]

theorem Center.fixed_end [LinearOrder K] [IsStrictOrderedRing K] (hc : a.Center w)
    (hd : a.nullity = 1) (he : OnSphere e) (hz : e ∈ a.H.ker) {t : K}
    (hu : OnSphere (w + t • e)) (h : a.low 2 Z = 0) :
    variation (w + t • e) Z = 0 := by
  by_cases ht : t = 0
  · simpa [ht] using hc.fixed h
  have hv : variation (w + t • e) Z = Z t • e := by
    rw [d_add,d_smul,hc.fixed h,fixed_axis hd he hz h,smul_zero,zero_add,zero_add]
  have hr : row (w + t • e) e = t := by
    rw [row_symm,map_add,map_smul,row_symm e w,hc.orthogonal _ hz,
      show row e e = 1 from he,smul_eq_mul,mul_one,zero_add]
  have h₀ := hu.tangent Z
  rw [hv,map_smul,hr,smul_eq_mul] at h₀
  rw [hv,(mul_eq_zero.mp h₀).resolve_right ht,zero_smul]

theorem nonsingular_loss (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v ≠ 0)
    (h : a.nullity = 0) (hu : OnSphere v) : 1 ≤ a.missing 1 := by
  by_contra! hm
  obtain ⟨T,hT⟩ := realize_test hp hw (-a.H v)
  obtain ⟨Z,hz,hZ⟩ := hv.realize hp hw (by omega) (T := T) (by
    intro z hz
    rw [subspace_zero h hz,hT,map_zero])
  apply hu.not_radial Z
  apply sub_eq_zero.mp
  apply subspace_zero h
  change a.H (_ - _) = 0
  rw [map_sub]
  apply LinearMap.ext
  intro z
  have he := hv.test_full hz z
  rw [hZ,hT,LinearMap.neg_apply,add_comm,← sub_eq_add_neg] at he
  exact he

end DataK
end Fuller.Algebraic
