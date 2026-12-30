module

public import Fuller.OrbitLoss

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

def fieldRate (t : VecK K (k+1)) : FieldK K n k := (LinearMap.applyₗ (a.F t)).comp a.J

theorem fieldRate_apply (t z : VecK K (k+1)) : a.fieldRate t z = a.J z (a.F t) := rfl

def velocityBracket (u z t : VecK K (k+1)) : K :=
  a.diffGamma u z (-(a.P.comp (a.J t))) (a.fieldRate t)
    (jacsK (contract (a.F t) (a.b 2)))

theorem velocityBracket_apply (u z t : VecK K (k+1)) :
    a.velocityBracket u z t =
      -a.P (a.J t (a.J z (a.F u) - a.J u (a.F z))) +
      a.P (jacsK (contract (a.F t) (a.b 2)) z (a.F u) + a.J z (a.J u (a.F t)) -
        (jacsK (contract (a.F t) (a.b 2)) u (a.F z) + a.J u (a.J z (a.F t)))) := rfl

theorem contract_sum (B : Block K n k (r+1)) (x y : VecK K n) :
    contract (x+y) B = contract x B + contract y B := by
  funext i J
  simp only [contract_apply,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem contract_scale (B : Block K n k (r+1)) (c : K) (x : VecK K n) :
    contract (c • x) B = c • contract x B := by
  funext i J
  simp only [contract_apply,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

def velocityForm (u z : VecK K (k+1)) : Dual K (VecK K (k+1)) where
  toFun := a.velocityBracket u z
  map_add' t t' := by
    simp only [velocityBracket_apply,map_add,LinearMap.add_apply,contract_sum,map_sub]
    abel
  map_smul' c t := by
    simp only [velocityBracket_apply,map_smul,LinearMap.smul_apply,contract_scale,
      RingHom.id_apply,map_add,map_sub,smul_eq_mul]
    ring

/-- Algebraic version of the rate in the frozen endpoint equation. -/
def rate (e w v : VecK K k) : K := a.velocityForm (aff w) (inc e) (aff v)

theorem rate_shift (e w v z : VecK K k) (t : K) :
    a.rate e w (v + t • z) = a.rate e w v +
      t * (a.rate e w (v + z) - a.rate e w v) := by
  simp only [rate,aff_add,map_add,map_smul,smul_eq_mul]
  ring

theorem rate_zero_line (e w u v : VecK K k)
    (hu : a.rate e w u = 0) (hv : a.rate e w v = 0)
    (hd : a.nullity = 1) (he : OnSphere e) (hk : e ∈ a.H.ker)
    (hc : a.Compat u) (hc' : a.Compat v) (hne : v ≠ u) :
    a.rate e w (u+e) = 0 := by
  obtain ⟨t,ht⟩ := nullity_one hd he hk (hc'.sub hc)
  have ht' : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    exact hne (sub_eq_zero.mp ht.symm)
  have hs := a.rate_shift e w u e t
  rw [ht,add_sub_cancel,hv,hu,zero_add,sub_zero] at hs
  exact (mul_eq_zero.mp hs.symm).resolve_left ht'

variable [Algebra ℝ K] {a} {v w e : VecK K k} {D : Dir K}

theorem Motion.compat (h : a.Motion s D v) (hs : 1 ≤ s) (ha : a.Switching) :
    a.Compat v := by
  apply (a.compat_iff v).mpr
  intro z
  have he := ha.derivative D z
  rw [h.adjoint,h.field hs] at he
  rw [gamma_apply,map_sub,sub_eq_add_neg]
  exact he

theorem Motion.rate (h : a.Motion s D v) (hs : 2 ≤ s)
    (hw : a.Compat w) (he : e ∈ a.H.ker) : a.rate e w v = 0 := by
  have hf : a.dF D = a.fieldRate (aff v) := LinearMap.ext (h.field (by omega))
  have hp : a.dP D = -(a.P.comp (a.J (aff v))) := LinearMap.ext h.adjoint
  have hz := a.derive_gamma D (aff w) (inc e)
  rw [a.gamma_skew (variation _ D),hw.radical he,show a.gamma (aff w) = 0 from hw,
    hp,hf,h.jac hs] at hz
  simp only [LinearMap.zero_apply,map_zero,neg_zero,add_zero] at hz
  exact hz.symm

end DataK
end Fuller.Algebraic
