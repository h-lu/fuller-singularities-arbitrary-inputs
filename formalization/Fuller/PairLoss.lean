module

public import Fuller.Center

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

open scoped Pointwise
variable {a} {v z y : VecK K k}

/-- A variation on controlled columns which detects an alternating pair
while vanishing on the prescribed velocity. -/
theorem separate_pair (hp : a.P ≠ 0) (hz : a.C z ∉ K ∙ a.W v) (hy : y ∉ K ∙ z) :
    ∃ L : VecK K k →ₗ[K] MatK K n, (∀ u, L u (a.W v) = 0) ∧
      a.test (inc z) (inc y) (assemble v 0 L) = 1 := by
  obtain ⟨β,hβ,hβ'⟩ := one_pair hy
  obtain ⟨φ,hφ,hφ'⟩ := one_pair hz
  obtain ⟨x,hx⟩ := LinearMap.surjective_iff_ne_zero.mpr hp 1
  exact ⟨β.smulRight (φ.smulRight x),by simp [hφ'],by simp [test,F_inc,hβ,hβ',hφ,hx]⟩

variable [Algebra ℝ K]

theorem Compat.no_pair (hv : a.Compat v) (hp : a.P ≠ 0) (hd : 1 < a.nullity)
    (hfree : ∀ L : VecK K k →ₗ[K] MatK K n, (∀ u, L u (a.W v) = 0) →
      ∃ Z : Dir K, a.low 1 Z = 0 ∧ a.dJ Z = assemble v 0 L)
    (hz : z ∈ a.H.ker) : a.C z ∈ K ∙ a.W v := by
  by_contra hn
  have hn' : z ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  obtain ⟨y,hy,hy'⟩ := off_line hd z hn'
  obtain ⟨L,hL,hL'⟩ := separate_pair hp hn hy'
  obtain ⟨Z,hZ,hZ'⟩ := hfree L hL
  have he := hv.test_pair hz hy hZ
  rw [hZ',hL'] at he
  exact one_ne_zero he

theorem Compat.collinear (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v ≠ 0)
    (hm : a.missing 1 ≤ a.nullity) (hd : 1 < a.nullity) (hz : z ∈ a.H.ker) :
    a.C z ∈ K ∙ a.W v :=
  hv.no_pair hp hd (hv.controlled hp hw hm) hz

end DataK
end Fuller.Algebraic
