module

public import Fuller.StaticEquality
public import Fuller.Cyclic

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] [Algebra ℝ K] {n k r s : ℕ}

def dForm (Z : Dir K) (φ : Dual K (VecK K n)) := row (variation (asVec φ) Z)

theorem derive_form (Z : Dir K) (φ : Dual K (VecK K n)) (x : VecK K n) :
    Z (φ x) = φ (variation x Z) + dForm Z φ x := d_forms Z φ x

theorem derive_dependence (p : ℕ → Dual K (VecK K n)) (c : VecK K s)
    (hc : p s = ∑ i : Fin s, c i • p i.val) (Z : Dir K) :
    dForm Z (p s) = ∑ i : Fin s, (c i • dForm Z (p i.val) + Z (c i) • p i.val) := by
  apply ext_axes
  intro j
  have he := congrArg Z (DFunLike.congr_fun hc (axisK j))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,map_sum,
    Z.leibniz,derive_form,d_axis,map_zero,zero_add] at he
  simp only [LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  simpa only [mul_comm] using he

namespace DataK
variable (a : DataK K n k) (v : VecK K k)

/-- Covectors P, P A, P A², ... for the frozen matrix at zero velocity. -/
def iter : ℕ → Dual K (VecK K n)
  | 0 => a.P
  | j+1 => (iter j).comp (a.A v)

omit [Algebra ℝ K] in
theorem iter_succ (j : ℕ) (x) : a.iter v (j+1) x = a.iter v j (a.A v x) := rfl

theorem iter_zero (Z : Dir K) : dForm Z (a.iter v 0) = a.dP Z := by
  simp [iter,P,dForm,dP]

variable {a v} {D Z : Dir K}

theorem iter_delta (hv : variation v Z = 0) (j : ℕ) (x : VecK K n) :
    dForm Z (a.iter v (j+1)) x = a.iter v j (a.dJ Z (aff v) x) +
      dForm Z (a.iter v j) (a.A v x) := by
  have he := a.iter_succ v j x
  apply_fun Z at he
  rw [derive_form,derive_form,a.iter_succ,a.derive_A,hv,map_zero,map_zero,
    LinearMap.zero_apply,add_zero,map_add] at he
  rw [add_comm (a.iter v j (a.dJ Z (aff v) x)),add_assoc] at he
  exact add_left_cancel he

theorem Motion.static_F (h : a.Motion s D v) (hs : 1 ≤ s) (hw : a.W v = 0) :
    a.dF D = 0 := LinearMap.ext fun u => by rw [h.field hs,hw,map_zero]; rfl

theorem Motion.static_J (h : a.Motion s D v) (hs : 2 ≤ s) (hw : a.W v = 0) :
    a.dJ D = 0 := by rw [h.jac hs,nextJ,hw,contract_zero,map_zero]

theorem Motion.static_v (h : a.Motion s D v) (hs : 1 ≤ s) (hw : a.W v = 0)
    (ht : finrank K a.C.ker = 0) : variation v D = 0 := by
  apply subspace_zero ht
  have he := a.derive_W D v
  rw [hw,variation_const_zero,h.static_F hs hw,LinearMap.zero_apply,zero_add] at he
  exact he.symm

theorem Motion.static_iter (h : a.Motion s D v) (hs : 2 ≤ s) (hw : a.W v = 0)
    (ht : finrank K a.C.ker = 0) (j : ℕ) :
    dForm D (a.iter v j) = -a.iter v (j+1) := by
  induction j with
  | zero =>
    rw [iter_zero]
    exact LinearMap.ext h.adjoint
  | succ j ih =>
    apply LinearMap.ext
    intro x
    rw [iter_delta (h.static_v (by omega) hw ht),h.static_J hs hw,ih]
    simp only [LinearMap.zero_apply,map_zero,zero_add,LinearMap.neg_apply]
    rfl

theorem Motion.iter_kills (h : a.Motion s D v) (hs : 2 ≤ s) (hw : a.W v = 0)
    (ht : finrank K a.C.ker = 0) (ha : a.Switching) (j : ℕ) (z : VecK K k) :
    a.iter v j (a.C z) = 0 := by
  induction j generalizing z with
  | zero => exact ha z
  | succ j ih =>
    have he := derive_form D (a.iter v j) (a.C z)
    rw [ih,map_zero,derive_C,h.static_F (by omega) hw,LinearMap.zero_apply,zero_add,
      ih,h.static_iter hs hw ht,LinearMap.neg_apply,zero_add] at he
    exact neg_eq_zero.mp he.symm

theorem Motion.iter_vary (h : a.Motion s D v) (hs : 2 ≤ s) (hw : a.W v = 0)
    (ht : finrank K a.C.ker = 0) (ha : a.Switching) (j : ℕ) (hz : a.low 1 Z = 0) :
    dForm Z (a.iter v j) ∈ a.C.range.dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨z,rfl⟩
  have he := derive_form Z (a.iter v j) (a.C z)
  rw [h.iter_kills hs hw ht ha,map_zero,derive_C,a.fixedF hz,LinearMap.zero_apply,zero_add,
    h.iter_kills hs hw ht ha,zero_add] at he
  exact he.symm

end DataK
end Fuller.Algebraic
