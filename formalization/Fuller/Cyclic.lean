module

public import Fuller.Interpolation
public import Fuller.Columns

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] {n m : ℕ}

def rows (p : ℕ → Dual K (VecK K n)) (m : ℕ) : VecK K n →ₗ[K] VecK K m :=
  LinearMap.pi fun i : Fin m => p i.val

theorem rows_card {p : ℕ → Dual K (VecK K n)} (h : Function.Surjective (rows p m)) :
    m ≤ n := by
  have he := LinearMap.finrank_range_le (rows p m)
  rw [LinearMap.range_eq_top.mpr h,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin] at he
  exact he

theorem rows_extend {p : ℕ → Dual K (VecK K n)} (h : Function.Surjective (rows p m))
    {x : VecK K n} (hx : rows p m x = 0) (hn : p m x ≠ 0) :
    Function.Surjective (rows p (m+1)) := by
  intro y
  obtain ⟨u,hu⟩ := h fun i => y i.castSucc
  let c := (y (Fin.last m) - p m u) / p m x
  refine ⟨u + c • x,?_⟩
  funext j
  cases j using Fin.lastCases with
  | last =>
    change p m (u + c • x) = _
    rw [map_add,map_smul,smul_eq_mul,show c * p m x = _ from div_mul_cancel₀ _ hn,add_sub_cancel]
  | cast i =>
    change rows p m (u + c • x) i = y i.castSucc
    rw [map_add,map_smul,hx,smul_zero,add_zero,hu]

/-- First linear dependence expressed in a consecutive, independent family
of covectors, with the latter independence stated as a surjective map. -/
theorem first_dependence (p : ℕ → Dual K (VecK K n)) (hp : p 0 ≠ 0) :
    ∃ (b : ℕ) (c : VecK K (b+1)), Function.Surjective (rows p (b+1)) ∧
      p (b+1) = ∑ i : Fin (b+1), c i • p i.val := by
  classical
  let S := (Finset.range (n+1)).filter fun m => Function.Surjective (rows p m)
  have h1 : 1 ∈ S := by
    have hs : Function.Surjective (rows p 1) := by
      intro y
      obtain ⟨u,hu⟩ := LinearMap.surjective_iff_ne_zero.mpr hp (y 0)
      refine ⟨u,funext fun i => ?_⟩
      rw [Subsingleton.elim i 0]
      exact hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (rows_card hs)),hs⟩
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image id ⟨1,h1⟩
  have hm' : 1 ≤ m := hmax 1 h1
  cases m with
  | zero => omega
  | succ b =>
    let m := b+1
    have h : Function.Surjective (rows p m) := (Finset.mem_filter.mp hm).2
    have hf (x : VecK K n) (hx : rows p m x = 0) : p m x = 0 := by
      by_contra hn
      have hs := rows_extend h hx hn
      exact Nat.not_succ_le_self m (hmax (m+1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (rows_card hs)),hs⟩))
    obtain ⟨i,hi⟩ := (rows p m).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
    let φ := (p m).comp i
    refine ⟨b,asVec φ,h,LinearMap.ext fun x => ?_⟩
    have he : p m x = φ (rows p m x) := by
      apply sub_eq_zero.mp
      change p m x - p m (i (rows p m x)) = 0
      rw [← map_sub]
      apply hf
      rw [map_sub,sub_eq_zero]
      exact (DFunLike.congr_fun hi _).symm
    rw [LinearMap.sum_apply,he,← row_asVec φ,row_apply,asVec_row]
    exact Finset.sum_congr rfl fun i _ => mul_comm (p i.val x) (asVec φ i)

end Fuller.Algebraic
