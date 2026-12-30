module

public import Fuller.GraphExtension
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {R : Subring (DualNumber K)} {ι : Type*}

abbrev Dir (K : Type*) [Field K] [Algebra ℝ K] := Derivation ℝ K K

def pair (x y : K) : DualNumber K := (x,y)

omit [CharZero K] [Algebra ℝ K] in
theorem pair_mul (x y a b : K) : pair x a * pair y b = pair (x*y) (x*b+y*a) := by
  apply TrivSqZeroExt.ext
  · rfl
  · change x * b + a * y = _
    change x * b + a * y = x * b + y * a
    rw [mul_comm a]

theorem Graph.exists_derivation (hg : Graph R)
    (hc : ∀ c : ℝ, pair (algebraMap ℝ K c) 0 ∈ R) :
    ∃ D : Dir K, ∀ x y, pair x y ∈ R → D x = y := by
  obtain ⟨T,ht,hT,hs⟩ := hg.complete
  choose f hf using hs
  let d : K → K := fun x => (f x).val.snd
  have hm (x) : pair x (d x) ∈ T := by
    have he : pair x (d x) = (f x).val := TrivSqZeroExt.ext (hf x).symm rfl
    rw [he]
    exact (f x).property
  have hu (x y : K) (h : pair x y ∈ T) : d x = y := by
    have he : f x = ⟨pair x y,h⟩ := hT.injective (hf x)
    exact congrArg (fun u : T => u.val.snd) he
  have hl (x y : K) : d (x*y) = x*d y + y*d x := by
    apply hu
    rw [← pair_mul]
    exact T.mul_mem (hm x) (hm y)
  let L : K →ₗ[ℝ] K :=
    { toFun := d
      map_add' := fun x y => hu _ _ (T.add_mem (hm x) (hm y))
      map_smul' := by
        intro c x
        change d (c • x) = c • d x
        rw [Algebra.smul_def,hl,hu _ _ (ht (hc c)),mul_zero,add_zero,Algebra.smul_def] }
  exact ⟨Derivation.mk' L hl,fun _ _ hx => hu _ _ (ht hx)⟩

open MvPolynomial

omit [CharZero K] in
theorem eval_pair_fst (x v : ι → K) (p : MvPolynomial ι ℝ) :
    proj K (aeval (fun i => pair (x i) (v i)) p) = aeval x p := by
  let φ : DualNumber K →ₐ[ℝ] K := TrivSqZeroExt.fstHom ℝ K K
  have he : φ.comp (aeval (fun i => pair (x i) (v i))) = aeval x :=
    MvPolynomial.algHom_ext fun i => by rw [AlgHom.comp_apply,aeval_X,aeval_X]; rfl
  exact DFunLike.congr_fun he p

/-- Every vector satisfying all equations linearized at the given tuple
is realized by a derivation of the ambient field. -/
theorem direction_exists (x v : ι → K)
    (ht : ∀ p : MvPolynomial ι ℝ, aeval x p = 0 →
      aeval (fun i => pair (x i) (v i)) p = 0) :
    ∃ D : Dir K, ∀ i, D (x i) = v i := by
  let φ : MvPolynomial ι ℝ →ₐ[ℝ] DualNumber K := aeval (fun i => pair (x i) (v i))
  let R := RingHom.range (R := MvPolynomial ι ℝ) φ.toRingHom
  have hg : Graph R := by
    rintro _ ⟨p,rfl⟩ h
    exact ht p ((eval_pair_fst x v p).symm.trans h)
  have hc : ∀ c : ℝ, pair (algebraMap ℝ K c) 0 ∈ R :=
    fun c => ⟨C c,aeval_C (fun i => pair (x i) (v i)) c⟩
  obtain ⟨D,hD⟩ := hg.exists_derivation hc
  exact ⟨D,fun i => hD _ _ ⟨X i,aeval_X (R := ℝ) (fun i => pair (x i) (v i)) i⟩⟩

theorem free_of_independent {x : ι → K} (h : AlgebraicIndependent ℝ x) (v : ι → K) :
    ∃ D : Dir K, ∀ i, D (x i) = v i := by
  apply direction_exists
  intro p hp
  have hh : Function.Injective (aeval x : MvPolynomial ι ℝ →ₐ[ℝ] K) := h
  rw [hh (hp.trans (map_zero _).symm),map_zero]

end Fuller.Algebraic
