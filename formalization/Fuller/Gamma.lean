module

public import Fuller.JetDirections

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

/-- Derivative of the frozen bracket in its jet variables. -/
def diffGamma (u z : VecK K (k+1)) (p : Dual K (VecK K n)) (B : FieldK K n k)
    (T : JacK K n k) :=
  p (a.J z (a.F u) - a.J u (a.F z)) +
    a.P (T z (a.F u) + a.J z (B u) - (T u (a.F z) + a.J u (B z)))

def test (u z : VecK K (k+1)) (T : JacK K n k) :=
  a.P (T z (a.F u) - T u (a.F z))

theorem test_add (u z : VecK K (k+1)) (T S : JacK K n k) :
    a.test u z (T+S) = a.test u z T + a.test u z S := by
  simp [test]; abel

theorem test_smul (u z : VecK K (k+1)) (c : K) (T : JacK K n k) :
    a.test u z (c • T) = c * a.test u z T := by
  simp [test,mul_sub]

variable [Algebra ℝ K]

theorem derive_gamma (Z : Dir K) (u z : VecK K (k+1)) :
    Z (a.gamma u z) = a.diffGamma u z (a.dP Z) (a.dF Z) (a.dJ Z) +
      a.gamma (variation u Z) z + a.gamma u (variation z Z) := by
  rw [gamma_apply,derive_P,d_sub,derive_J,derive_J,derive_F,derive_F]
  simp only [gamma_apply,diffGamma,map_add,map_sub]
  abel

theorem derive_fixed (Z : Dir K) (hz : a.low 1 Z = 0) (u z : VecK K (k+1)) :
    Z (a.gamma u z) = a.test u z (a.dJ Z) +
      a.gamma (variation u Z) z + a.gamma u (variation z Z) := by
  rw [derive_gamma,diffGamma,a.fixedP hz,a.fixedF hz]
  simp [test]

theorem derive_frozen (Z : Dir K) (hz : a.low 2 Z = 0) (u z : VecK K (k+1)) :
    Z (a.gamma u z) = a.gamma (variation u Z) z + a.gamma u (variation z Z) := by
  rw [a.derive_fixed Z (a.low_succ.mp hz).1,a.fixedJ hz]
  simp [test]

variable {a} {Z : Dir K} {v z y : VecK K k}

theorem test_radicals {u z : VecK K (k+1)} (hu : a.gamma u = 0) (hz : a.gamma z = 0)
    (hf : a.low 1 Z = 0) : a.test u z (a.dJ Z) = 0 := by
  have he := a.derive_fixed Z hf u z
  rw [a.gamma_skew (variation u Z),hz,hu] at he
  simpa using he.symm

theorem Compat.test (hv : a.Compat v) (hz : z ∈ a.H.ker)
    (hf : a.low 1 Z = 0) : a.test (aff v) (inc z) (a.dJ Z) = 0 :=
  test_radicals hv (hv.radical hz) hf

theorem Compat.test_pair (hv : a.Compat v) (hz : z ∈ a.H.ker) (hy : y ∈ a.H.ker)
    (hf : a.low 1 Z = 0) : a.test (inc z) (inc y) (a.dJ Z) = 0 :=
  test_radicals (hv.radical hz) (hv.radical hy) hf

theorem Compat.test_full (hv : a.Compat v) (hf : a.low 1 Z = 0) (z : VecK K k) :
    a.test (aff v) (inc z) (a.dJ Z) + a.H (variation v Z) z = 0 := by
  have he := a.derive_fixed Z hf (aff v) (inc z)
  rw [d_aff,show a.gamma (aff v) = 0 from hv] at he
  simpa [H_apply] using he.symm

theorem Compat.free (hv : a.Compat v) (hf : a.low 2 Z = 0) :
    variation v Z ∈ a.H.ker := by
  apply (a.in_kernel _).mpr
  intro z
  have he := hv.test_full (a.low_succ.mp hf).1 z
  rw [a.fixedJ hf] at he
  simpa [DataK.test,H_apply] using he

theorem Compat.room (hv : a.Compat v) (hr : 2 ≤ r) :
    extra (a.low r) (variation v) ≤ a.nullity :=
  extra_le_space fun _ hz => hv.free (a.low_mono hr hz)

theorem kernel_fixed (hz : z ∈ a.H.ker) (hf : a.low 2 Z = 0) : variation z Z ∈ a.H.ker := by
  apply (a.in_kernel _).mpr
  intro y
  have he := a.derive_frozen Z hf (inc z) (inc y)
  rw [(a.in_kernel _).mp hz,d_inc,d_inc,(a.in_kernel _).mp hz] at he
  simpa using he.symm

end DataK
end Fuller.Algebraic
