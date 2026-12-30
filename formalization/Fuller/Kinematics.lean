module

public import Fuller.BlockMaps
public import Fuller.Normalized

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

def F : FieldK K n k := fieldsK (a.b 0)
def C : VecK K k →ₗ[K] VecK K n := a.F.comp inc
def J : JacK K n k := jacsK (a.b 1)
def P : Dual K (VecK K n) := row a.p
def W (v : VecK K k) : VecK K n := a.F (aff v)
def A (v : VecK K k) : MatK K n := a.J (aff v)

theorem F_inc (z : VecK K k) : a.F (inc z) = a.C z := rfl
theorem F_aff (v : VecK K k) : a.F (aff v) = a.W v := rfl

theorem W_add (v z : VecK K k) : a.W (v+z) = a.W v + a.C z := by
  rw [W,aff_add,map_add]; rfl

theorem W_sub (v w : VecK K k) : a.W v - a.W w = a.C (v-w) := by
  rw [W,W,← map_sub,aff_sub]; rfl

/-- Projected commutator, with drift included and sign ordered as [fᵤ,f_z]. -/
def gamma : VecK K (k+1) →ₗ[K] Dual K (VecK K (k+1)) where
  toFun u :=
    { toFun := fun z => a.P (a.J z (a.F u) - a.J u (a.F z))
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [mul_sub] }
  map_add' u v := by apply LinearMap.ext; intro z; simp; abel
  map_smul' c u := by apply LinearMap.ext; intro z; simp [mul_sub]

theorem gamma_apply (u z : VecK K (k+1)) :
    a.gamma u z = a.P (a.J z (a.F u) - a.J u (a.F z)) := rfl

theorem gamma_skew (u z : VecK K (k+1)) : a.gamma u z = -a.gamma z u := by
  rw [gamma_apply,gamma_apply,← map_neg,neg_sub]

/-- The left kernel, equal to the right kernel by skew symmetry. -/
def H : VecK K k →ₗ[K] Dual K (VecK K k) where
  toFun z := (a.gamma (inc z)).comp inc
  map_add' z w := by apply LinearMap.ext; intro y; simp
  map_smul' c z := by apply LinearMap.ext; intro y; simp

theorem H_apply (z y : VecK K k) : a.H z y = a.gamma (inc z) (inc y) := rfl

theorem H_skew (z y : VecK K k) : a.H z y = -a.H y z := a.gamma_skew _ _

def Compat (v : VecK K k) : Prop := a.gamma (aff v) = 0

def nullity := finrank K a.H.ker

theorem compat_iff (v : VecK K k) :
    a.Compat v ↔ ∀ z : VecK K k, a.gamma (aff v) (inc z) = 0 := by
  constructor
  · intro h z
    rw [show a.gamma (aff v) = 0 from h]
    rfl
  · intro h
    apply LinearMap.ext
    intro u
    rw [split_aff v u,map_add,map_smul,h]
    have he : a.gamma (aff v) (aff v) = 0 := by simp [gamma_apply]
    simp [he]

theorem in_kernel (z : VecK K k) : z ∈ a.H.ker ↔
    ∀ y, a.gamma (inc z) (inc y) = 0 :=
  ⟨fun h y => DFunLike.congr_fun (show a.H z = 0 from h) y,
    fun h => LinearMap.ext h⟩

variable {a} {v w z : VecK K k}

theorem Compat.sub (hv : a.Compat v) (hw : a.Compat w) : v-w ∈ a.H.ker := by
  apply (a.in_kernel _).mpr
  intro y
  rw [← aff_sub,map_sub,show a.gamma (aff v) = 0 from hv,
    show a.gamma (aff w) = 0 from hw,sub_zero]
  rfl

theorem Compat.radical (hv : a.Compat v) (hz : z ∈ a.H.ker) : a.gamma (inc z) = 0 := by
  apply LinearMap.ext
  intro u
  rw [split_aff v u,map_add,map_smul,(a.in_kernel z).mp hz,a.gamma_skew,
    show a.gamma (aff v) = 0 from hv]
  simp

theorem Compat.add (hv : a.Compat v) (hz : z ∈ a.H.ker) : a.Compat (v+z) := by
  rw [Compat,aff_add,map_add,show a.gamma (aff v) = 0 from hv,hv.radical hz,add_zero]

end DataK
end Fuller.Algebraic
