module

public import Fuller.PairLoss

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

/-- Brackets of field relations against the value space. -/
def relationMap (S : Submodule K (VecK K (k+1))) :
    S →ₗ[K] Dual K a.F.range where
  toFun d := -((a.P.comp (a.J d.val)).comp a.F.range.subtype)
  map_add' d e := by apply LinearMap.ext; intro x; simp [add_comm]
  map_smul' c d := by apply LinearMap.ext; intro x; simp

theorem relation_apply (S : Submodule K (VecK K (k+1))) (d : S) (x : a.F.range) :
    a.relationMap S d x = -a.P (a.J d.val x.val) := rfl

variable {a} {v : VecK K k} {δ : VecK K (k+1)} {S : Submodule K (VecK K (k+1))}

theorem relation_null (hf : a.F δ = 0) (hg : a.gamma δ = 0) (hm : δ ∈ S) :
    a.relationMap S ⟨δ,hm⟩ = 0 := by
  apply LinearMap.ext
  rintro ⟨_,u,rfl⟩
  rw [relation_apply]
  have he := DFunLike.congr_fun hg u
  simpa [gamma_apply,hf] using he

theorem relation_strict (hf : a.F δ = 0) (hg : a.gamma δ = 0) (hm : δ ∈ S)
    (hn : δ ≠ 0) : rk (a.relationMap S) < finrank K S := by
  have hp : finrank K (a.relationMap S).ker ≠ 0 := fun h =>
    hn (congrArg Subtype.val (subspace_zero h (x := ⟨δ,hm⟩) (relation_null hf hg hm)))
  have he := (a.relationMap S).finrank_range_add_finrank_ker
  unfold rk
  omega

variable [Algebra ℝ K]

/-- Allow all controlled derivative variations annihilating W. -/
def FreeControlled (a : DataK K n k) (v : VecK K k) : Prop :=
  ∀ L : VecK K k →ₗ[K] MatK K n, (∀ u, L u (a.W v) = 0) →
    ∃ Z : Dir K, a.low 1 Z = 0 ∧ a.dJ Z = assemble v 0 L

theorem vary_relation {Z : Dir K} (hf : a.F δ = 0) (hz : a.low 1 Z = 0) :
    a.F (variation δ Z) = 0 := by
  have he := a.derive_F Z δ
  rw [hf,variation_const_zero,a.fixedF hz,LinearMap.zero_apply,zero_add] at he
  exact he.symm

theorem FreeControlled.onto (hfree : a.FreeControlled v) (hp : a.P ≠ 0)
    (hf : a.F δ = 0) (hg : a.gamma δ = 0) (hn : side v δ ≠ 0)
    (hd : ∀ Z, a.low 1 Z = 0 → variation δ Z ∈ S)
    (φ : Dual K a.F.range) (hφ : φ (a.F.rangeRestrict (aff v)) = 0) :
    φ ∈ (a.relationMap S).range := by
  obtain ⟨χ,hχ⟩ := φ.exists_extend
  have hχ' (u : VecK K (k+1)) : χ (a.F u) = φ (a.F.rangeRestrict u) :=
    DFunLike.congr_fun hχ (a.F.rangeRestrict u)
  obtain ⟨β,hβ⟩ := one_at hn (K := K)
  obtain ⟨x,hx⟩ := LinearMap.surjective_iff_ne_zero.mpr hp 1
  let M := χ.smulRight x
  have hM : M (a.W v) = 0 := by
    simp only [M,LinearMap.smulRight_apply,W,hχ',hφ,zero_smul]
  obtain ⟨Z,hZ,hZ'⟩ := hfree (β.smulRight M) (by simp [hM])
  refine ⟨⟨variation δ Z,hd Z hZ⟩, LinearMap.ext ?_⟩
  rintro ⟨_,u,rfl⟩
  rw [relation_apply]
  change -a.P (a.J (variation δ Z) (a.F u)) = φ (a.F.rangeRestrict u)
  rw [← hχ']
  have he := a.derive_fixed Z hZ δ u
  rw [hg,hZ',test,gamma_apply,hf,vary_relation hf hZ] at he
  simp [assemble,hβ,M,hx] at he
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg,add_comm]; exact he.symm)

theorem FreeControlled.rank (hfree : a.FreeControlled v) (hp : a.P ≠ 0)
    (hf : a.F δ = 0) (hg : a.gamma δ = 0) (hn : side v δ ≠ 0)
    (hm : δ ∈ S) (hd : ∀ Z, a.low 1 Z = 0 → variation δ Z ∈ S) :
    rk a.F ≤ finrank K S := by
  let L : Dual K a.F.range →ₗ[K] K := LinearMap.applyₗ (a.F.rangeRestrict (aff v))
  have hm' : L.ker ≤ (a.relationMap S).range := fun φ hφ =>
    hfree.onto hp hf hg hn hd φ hφ
  have h₁ := Submodule.finrank_mono hm'
  have h₂ := L.finrank_range_add_finrank_ker
  rw [finrank_dual] at h₂
  have h₃ : finrank K L.range ≤ 1 := (Submodule.finrank_le _).trans_eq (finrank_self K)
  have h₄ := relation_strict hf hg hm (fun he => hn (he ▸ map_zero _))
  unfold rk at *
  omega

theorem FreeControlled.stationary_rank (hfree : a.FreeControlled v) (hp : a.P ≠ 0)
    (hw : a.W v = 0) (hf : a.F δ = 0) (hg : a.gamma δ = 0) (hn : side v δ ≠ 0)
    (hm : δ ∈ S) (hd : ∀ Z, a.low 1 Z = 0 → variation δ Z ∈ S) :
    rk a.F < finrank K S := by
  have hz : a.F.rangeRestrict (aff v) = 0 := Subtype.ext hw
  have hs : Function.Surjective (a.relationMap S) :=
    fun φ => hfree.onto hp hf hg hn hd φ (by rw [hz,map_zero])
  have he := relation_strict hf hg hm (fun he => hn (he ▸ map_zero _))
  rw [rk_surj hs,finrank_dual] at he
  exact he

end DataK
end Fuller.Algebraic
