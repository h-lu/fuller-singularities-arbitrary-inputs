module

public import Fuller.RelationRank

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

open scoped Pointwise

theorem rank_add : rk a.F + finrank K a.F.ker = k+1 := by
  simpa [VecK,rk] using a.F.finrank_range_add_finrank_ker

theorem controlled_rank_add : rk a.C + finrank K a.C.ker = k := by
  simpa [VecK,rk] using a.C.finrank_range_add_finrank_ker

variable [Algebra ℝ K] {a} {v z : VecK K k}

theorem low_rank (hv : a.Compat v) (hp : a.P ≠ 0) (hfree : a.FreeControlled v)
    (hz : z ∈ a.H.ker) (hn : z ≠ 0) (hc : a.C z ∈ K ∙ a.W v) :
    rk a.F ≤ finrank K a.F.ker := by
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp hc
  let δ := inc z - c • aff v
  have hf : a.F δ = 0 := by rw [show δ = _ from rfl,map_sub,map_smul,F_aff,F_inc,he,sub_self]
  have hg : a.gamma δ = 0 := by
    unfold δ
    rw [map_sub,map_smul,hv.radical hz,show a.gamma (aff v) = 0 from hv,smul_zero,sub_zero]
  have hδ : side v δ ≠ 0 := by simpa [δ]
  exact hfree.rank hp hf hg hδ hf (fun _ => vary_relation hf)

theorem kernel_movement {D : Dir K} {u : VecK K (k+1)} (h : a.F u = 0) :
    a.dF D u ∈ a.F.range := by
  have he := a.derive_F D u
  rw [h,variation_const_zero] at he
  exact ⟨-(variation u D),by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left he.symm).symm⟩

/-- Detect one independent value condition per field relation by testing
in any nonzero direction transverse to the value range. -/
def normalMap (a : DataK K n k) (φ : Dual K (VecK K n)) :
    Block K n k 0 →ₗ[K] Dual K a.F.ker where
  toFun B := (φ.comp (fieldsK B)).comp a.F.ker.subtype
  map_add' B C := by apply LinearMap.ext; intro z; simp
  map_smul' c B := by apply LinearMap.ext; intro z; simp

theorem value_rank_loss (hr : rk a.F < n) : finrank K a.F.ker ≤ a.arraysOnly.missing 0 := by
  have hlt : a.F.range < ⊤ := lt_top_iff_ne_top.mpr (by
    intro he
    rw [rk,he,finrank_top,finrank_pi,Fintype.card_fin] at hr
    exact (lt_irrefl _ hr))
  obtain ⟨φ,hφ,hφ'⟩ := a.F.range.exists_le_ker_of_lt_top hlt
  have hs : Function.Surjective (a.normalMap φ) := by
    intro ψ
    obtain ⟨β,hβ⟩ := ψ.exists_extend
    obtain ⟨M,hM⟩ := through_dual φ hφ β
    refine ⟨fieldsK.symm M,LinearMap.ext fun z => ?_⟩
    change φ (fieldsK (fieldsK.symm M) z.val) = _
    rw [LinearEquiv.apply_symm_apply,hM]
    exact DFunLike.congr_fun hβ z
  rw [← finrank_dual,← rk_surj hs]
  refine loss_constraint _ fun D _ => LinearMap.ext fun z => ?_
  exact hφ' (kernel_movement (D := D) (a := a) (u := z.val) z.2)

theorem Motion.no_collinear {D : Dir K} (h : a.Motion s D v) (hk : k+2 ≤ 2*n)
    (hv : a.Compat v) (hp : a.P ≠ 0) (hw : a.W v ≠ 0) (ht : a.missing s = 0)
    (hfree : a.FreeControlled v) (hz : z ∈ a.H.ker) (hn : z ≠ 0) :
    a.C z ∉ K ∙ a.W v := by
  intro hc
  have hs := low_rank hv hp hfree hz hn hc
  have := a.rank_add
  have hl := value_rank_loss (a := a) (by omega)
  exact (h.field_rank hw ht).not_ge (hs.trans hl)

end DataK
end Fuller.Algebraic
