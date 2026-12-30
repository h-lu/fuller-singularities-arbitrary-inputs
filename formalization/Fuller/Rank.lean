module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K X Y Z W : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
  [AddCommGroup W] [Module K W]

def rk (f : X →ₗ[K] Y) := finrank K (LinearMap.range f)

def extra (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) :=
  finrank K (Submodule.map g (LinearMap.ker f))

theorem rk_surj {f : X →ₗ[K] Y} (h : Function.Surjective f) : rk f = finrank K Y := by
  rw [rk,LinearMap.range_eq_top.mpr h,finrank_top]

theorem rk_le [FiniteDimensional K Y] (f : X →ₗ[K] Y) : rk f ≤ finrank K Y :=
  Submodule.finrank_le _

theorem rk_mono [FiniteDimensional K Y] {f : X →ₗ[K] Y} {g : X →ₗ[K] Z}
    (h : ∀ x, f x = 0 → g x = 0) : rk g ≤ rk f := by
  obtain ⟨i,hi⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have he : LinearMap.range g ≤ LinearMap.range (g.comp i) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨f.rangeRestrict x,sub_eq_zero.mp ?_⟩
    rw [LinearMap.comp_apply,← map_sub]
    apply h
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hi (f.rangeRestrict x))
  exact (Submodule.finrank_mono he).trans (LinearMap.finrank_range_le _)

theorem rk_congr [FiniteDimensional K Y] [FiniteDimensional K Z] {f : X →ₗ[K] Y}
    {g : X →ₗ[K] Z} (h : ∀ x, f x = 0 ↔ g x = 0) : rk f = rk g :=
  le_antisymm (rk_mono fun x => (h x).mpr) (rk_mono fun x => (h x).mp)

theorem extra_le [FiniteDimensional K Z] (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) :
    extra f g ≤ finrank K Z := Submodule.finrank_le _

theorem extra_mono [FiniteDimensional K Z] {f : X →ₗ[K] Y} {g : X →ₗ[K] W}
    (h : ∀ x, f x = 0 → g x = 0) (p : X →ₗ[K] Z) : extra f p ≤ extra g p :=
  Submodule.finrank_mono (Submodule.map_mono (show f.ker ≤ g.ker from fun x => h x))

theorem extra_congr [FiniteDimensional K Z] {f : X →ₗ[K] Y} {g : X →ₗ[K] W}
    (h : ∀ x, f x = 0 ↔ g x = 0) (p : X →ₗ[K] Z) : extra f p = extra g p :=
  le_antisymm (extra_mono (fun x => (h x).mp) p) (extra_mono (fun x => (h x).mpr) p)

/-- Rank of a joint variation, measuring the second block while the
first is held fixed. The common domain can be infinite dimensional. -/
theorem rk_prod [FiniteDimensional K Y] [FiniteDimensional K Z] (f : X →ₗ[K] Y)
    (g : X →ₗ[K] Z) : rk (f.prod g) = rk f + extra f g := by
  let R := (f.prod g).range
  let P := (LinearMap.fst K Y Z).domRestrict R
  let Q := ((LinearMap.snd K Y Z).domRestrict R).domRestrict P.ker
  have hP : P.range = f.range := by
    ext y
    constructor
    · rintro ⟨⟨_,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨_,x,rfl⟩,rfl⟩
  have hQ : Q.range = Submodule.map g f.ker := by
    ext z
    constructor
    · rintro ⟨⟨⟨_,x,rfl⟩,hx⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨⟨_,x,rfl⟩,hx⟩,rfl⟩
  have hi : Function.Injective Q := by
    intro x y he
    exact Subtype.ext (Subtype.ext (Prod.ext
      ((show P x.val = 0 from x.property).trans (show P y.val = 0 from y.property).symm) he))
  have hh := P.finrank_range_add_finrank_ker
  rw [hP,← LinearMap.finrank_range_of_inj hi,hQ] at hh
  exact hh.symm

theorem extra_swap [FiniteDimensional K Y] [FiniteDimensional K Z] [FiniteDimensional K W]
    (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) (h : X →ₗ[K] W) :
    extra f g + extra (f.prod g) h = extra f h + extra (f.prod h) g := by
  have he : rk ((f.prod g).prod h) = rk ((f.prod h).prod g) :=
    rk_congr fun x => by simp [and_assoc,and_left_comm,and_comm]
  rw [rk_prod,rk_prod,rk_prod,rk_prod] at he
  omega

end Fuller.Algebraic
