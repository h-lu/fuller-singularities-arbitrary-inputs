module

public import Fuller.Rank
public import Fuller.OptionRelation

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open MvPolynomial
variable {ι : Type*}

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

def variation (x : ι → K) : Dir K →ₗ[K] (ι → K) where
  toFun D i := D (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero K] in
theorem variation_zero {x : ι → K} {D : Dir K} :
    variation x D = 0 ↔ ∀ i, D (x i) = 0 := funext_iff

theorem rk_independent [Fintype ι] {x : ι → K} (h : AlgebraicIndependent ℝ x) :
    rk (variation x) = Fintype.card ι := by
  rw [← finrank_pi K]
  apply rk_surj
  intro v
  obtain ⟨D,hD⟩ := free_of_independent h v
  exact ⟨D,funext hD⟩

theorem select [Fintype ι] (x : ι → K) :
    ∃ s : Finset ι, s.card = rk (variation x) ∧
      AlgebraicIndependent ℝ (fun i : s => x i) := by
  classical
  let S := Finset.univ.filter fun s : Finset ι =>
    AlgebraicIndependent ℝ (fun i : s => x i)
  have h₀ : S.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,independent_of_free ?_⟩⟩
    exact fun _ => ⟨0,fun i => False.elim (Finset.notMem_empty _ i.2)⟩
  obtain ⟨s,hs,hmax⟩ := S.exists_max_image Finset.card h₀
  have hi := (Finset.mem_filter.mp hs).2
  refine ⟨s,?_,hi⟩
  rw [← Fintype.card_coe s,← rk_independent hi]
  refine rk_congr fun D => ⟨fun h => variation_zero.mpr fun j => ?_,
    fun h => variation_zero.mpr fun i => variation_zero.mp h i⟩
  by_cases hj : j ∈ s
  · exact variation_zero.mp h ⟨j,hj⟩
  by_contra hn
  apply (Nat.not_succ_le_self s.card)
  rw [Nat.succ_eq_add_one,← Finset.card_insert_of_notMem hj]
  apply hmax
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,independent_of_free ?_⟩
  intro v
  obtain ⟨E,hE⟩ := free_of_independent hi
    (fun i => v ⟨i.1,Finset.mem_insert_of_mem i.2⟩)
  let a := (v ⟨j,Finset.mem_insert_self _ _⟩ - E (x j)) / D (x j)
  refine ⟨E + a • D,fun i => ?_⟩
  change E (x i) + a * D (x i) = v i
  rcases Finset.mem_insert.mp i.2 with hi|hi
  · rcases i with ⟨i,hi'⟩
    dsimp at hi ⊢
    subst i
    rw [show a * D (x j) = _ from div_mul_cancel₀ _ hn,add_sub_cancel]
  · rw [show D (x i) = 0 from variation_zero.mp h ⟨i,hi⟩,mul_zero,add_zero]
    exact hE ⟨i,hi⟩

theorem excess_relation [Fintype ι] (x : ι → K) (s : Finset ι)
    (h : rk (variation x) ≤ s.card) (y : K)
    (hy : ∀ D : Dir K, variation x D = 0 → D y = 0) :
    ¬ AlgebraicIndependent ℝ (push (fun i : s => x i) y) := by
  intro hi
  have he : rk (variation (push (fun i : s => x i) y)) ≤ rk (variation x) := by
    refine rk_mono fun D hD => variation_zero.mpr ?_
    rintro (_|i)
    · exact hy _ hD
    · exact variation_zero.mp hD i
  rw [rk_independent hi,Fintype.card_option,Fintype.card_coe] at he
  omega

end Fuller.Algebraic
