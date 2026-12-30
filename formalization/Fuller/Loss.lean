module

public import Fuller.Rank

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K X Y Z W : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
  [AddCommGroup W] [Module K W]

/-- Number of lost degrees of freedom in g with f fixed. -/
def loss (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) : ℕ := finrank K Z - extra f g

theorem extra_add_loss [FiniteDimensional K Z] (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) :
    extra f g + loss f g = finrank K Z := Nat.add_sub_of_le (extra_le f g)

theorem loss_swap [FiniteDimensional K Y] [FiniteDimensional K Z] [FiniteDimensional K W]
    (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) (h : X →ₗ[K] W) :
    loss (f.prod h) g + extra (f.prod g) h = loss f g + extra f h := by
  have := extra_swap f g h
  have := extra_add_loss f g
  have := extra_add_loss (f.prod h) g
  omega

theorem extra_zero {f : X →ₗ[K] Y} {g : X →ₗ[K] Z}
    (h : ∀ x, f x = 0 → g x = 0) : extra f g = 0 := by
  have hz : Submodule.map g f.ker = ⊥ := by
    refine bot_unique ?_
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  rw [extra,hz,finrank_bot]

theorem extra_le_space {f : X →ₗ[K] Y} {g : X →ₗ[K] Z} {S : Submodule K Z}
    [FiniteDimensional K S] (h : ∀ x, f x = 0 → g x ∈ S) : extra f g ≤ finrank K S := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

variable [FiniteDimensional K Z] {f : X →ₗ[K] Y} {g : X →ₗ[K] Z}

theorem extra_zero_iff : extra f g = 0 ↔ ∀ x, f x = 0 → g x = 0 := by
  refine ⟨fun h x hx => ?_,extra_zero⟩
  have he := Submodule.finrank_eq_zero.mp (show finrank K (Submodule.map g f.ker) = 0 from h)
  have hm : g x ∈ Submodule.map g f.ker := ⟨x,hx,rfl⟩
  rw [he] at hm
  exact hm

theorem realize_all (h : loss f g = 0) (z : Z) : ∃ x, f x = 0 ∧ g x = z := by
  have he := extra_add_loss f g
  rw [h,add_zero] at he
  have ht := Submodule.eq_top_of_finrank_eq
    (show finrank K (Submodule.map g f.ker) = finrank K Z from he)
  change z ∈ Submodule.map g f.ker
  rw [ht]
  exact Submodule.mem_top

theorem loss_constraint (L : Z →ₗ[K] W) (hc : ∀ x, f x = 0 → L (g x) = 0) :
    rk L ≤ loss f g := by
  have he := extra_le_space (S := L.ker) hc
  have hb := L.finrank_range_add_finrank_ker
  rw [loss,rk]
  omega

theorem realize_constraint (L : Z →ₗ[K] W) (hc : ∀ x, f x = 0 → L (g x) = 0)
    (h : loss f g ≤ rk L) {z : Z} (hz : L z = 0) : ∃ x, f x = 0 ∧ g x = z := by
  have he : Submodule.map g f.ker ≤ L.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact hc x hx
  have hf : Submodule.map g f.ker = L.ker := by
    apply Submodule.eq_of_le_of_finrank_le he
    have hb := L.finrank_range_add_finrank_ker
    unfold loss extra rk at h
    omega
  change z ∈ Submodule.map g f.ker
  rw [hf]
  exact hz

variable [FiniteDimensional K W]

theorem loss_map (L : Z →ₗ[K] W) (hs : Function.Surjective L) {S : Submodule K W}
    (hc : ∀ x, f x = 0 → L (g x) ∈ S) : finrank K W - finrank K S ≤ loss f g := by
  have he := loss_constraint (f := f) (g := g) (S.mkQ.comp L)
    fun x hx => (Submodule.Quotient.mk_eq_zero S).mpr (hc x hx)
  rw [rk_surj (f := S.mkQ.comp L) (S.mkQ_surjective.comp hs)] at he
  have := S.finrank_quotient_add_finrank
  omega

theorem realize_map (L : Z →ₗ[K] W) (hs : Function.Surjective L) {S : Submodule K W}
    (hc : ∀ x, f x = 0 → L (g x) ∈ S) (h : loss f g ≤ finrank K W - finrank K S)
    {z : Z} (hz : L z ∈ S) : ∃ x, f x = 0 ∧ g x = z := by
  refine realize_constraint (S.mkQ.comp L)
    (fun x hx => (Submodule.Quotient.mk_eq_zero S).mpr (hc x hx)) ?_
    ((Submodule.Quotient.mk_eq_zero S).mpr hz)
  rw [rk_surj (f := S.mkQ.comp L) (S.mkQ_surjective.comp hs)]
  have := S.finrank_quotient_add_finrank
  omega

end Fuller.Algebraic
