module

public import Fuller.Loss
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open scoped Pointwise

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

theorem one_at {x : X} (hx : x ≠ 0) : ∃ φ : Dual K X, φ x = 1 := by
  let L := (LinearMap.id (R := K) (M := K)).smulRight x
  have hi : L.ker = ⊥ := by
    ext c
    change c • x = 0 ↔ c = 0
    simp [hx]
  obtain ⟨φ,hφ⟩ := L.exists_leftInverse_of_injective hi
  exact ⟨φ,by simpa [L] using DFunLike.congr_fun hφ 1⟩

theorem one_off {x : X} {S : Submodule K X} (hx : x ∉ S) :
    ∃ φ : Dual K X, φ x = 1 ∧ ∀ y ∈ S, φ y = 0 := by
  have hn : S.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero S).mp hx
  obtain ⟨φ,hφ⟩ := one_at (K := K) hn
  refine ⟨φ.comp S.mkQ,hφ,fun y hy => ?_⟩
  rw [LinearMap.comp_apply,show S.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hy,map_zero]

theorem one_pair {x y : X} (hy : y ∉ (K ∙ x)) :
    ∃ φ : Dual K X, φ y = 1 ∧ φ x = 0 := by
  obtain ⟨φ,hφ,h⟩ := one_off hy
  exact ⟨φ,hφ,h x (Submodule.mem_span_singleton_self _)⟩

theorem choose_apply {x : X} (hx : x ≠ 0) (y : Y) : ∃ L : X →ₗ[K] Y, L x = y := by
  obtain ⟨φ,hφ⟩ := one_at (K := K) hx
  exact ⟨φ.smulRight y,by simp [hφ]⟩

theorem choose_dual {x : X} (hx : x ≠ 0)
    {y : X} (hy : y ∉ (K ∙ x)) (b c : K) :
    ∃ L : Dual K X, L x = b ∧ L y = c := by
  obtain ⟨p,hp⟩ := one_at (K := K) hx
  obtain ⟨φ,hφ,h₀⟩ := one_pair hy
  refine ⟨b • p + (c - b * p y) • φ,by simp [hp,h₀],?_⟩
  simp [hφ]

theorem finrank_dual [FiniteDimensional K X] : finrank K (Dual K X) = finrank K X := by
  exact finrank_linearMap_self K K X

theorem subspace_zero {S : Submodule K X} [FiniteDimensional K S] (h : finrank K S = 0)
    {x : X} (hx : x ∈ S) : x = 0 := by
  rw [Submodule.finrank_eq_zero.mp h] at hx
  exact hx

theorem nonzero_member {S : Submodule K X} (h : 0 < finrank K S) :
    ∃ x ∈ S, x ≠ (0 : X) := by
  by_contra! hn
  have he : S = ⊥ := bot_unique fun x hx => hn _ hx
  rw [he,finrank_bot] at h
  exact (lt_irrefl _ h)

theorem off_line {S : Submodule K X} (h : 1 < finrank K S) (x : X) (hx : x ≠ 0) :
    ∃ y ∈ S, y ∉ (K ∙ x) := by
  by_contra! hn
  have he : S ≤ K ∙ x := fun y hy => hn _ hy
  exact h.not_ge ((Submodule.finrank_mono he).trans_eq (finrank_span_singleton hx))

theorem through_dual (p : Dual K X) (h : p ≠ 0) (L : Dual K Y) :
    ∃ M : Y →ₗ[K] X, ∀ y, p (M y) = L y := by
  obtain ⟨x,hx⟩ := LinearMap.surjective_iff_ne_zero.mpr h 1
  exact ⟨L.smulRight x,by simp [hx]⟩

end Fuller.Algebraic
