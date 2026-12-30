module

public import Fuller.ValueLoss

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

/-- Independent tests on the controlled part at a fixed control. -/
abbrev ValueTests := (a.C.ker →ₗ[K] (VecK K n ⧸ a.C.range)) × Dual K a.C.range

def valueTests (v : VecK K k) (i : a.C.range →ₗ[K] VecK K k) :
    Block K n k 0 →ₗ[K] (VecK K n × a.ValueTests) where
  toFun B :=
    let T := fieldsK B
    (T (aff v), (a.C.range.mkQ.comp (T.comp inc)).comp a.C.ker.subtype,
      (a.P.comp (T.comp inc)).comp i)
  map_add' B D := by
    apply Prod.ext
    · simp
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp
  map_smul' c B := by
    apply Prod.ext
    · simp
    apply Prod.ext <;> apply LinearMap.ext <;> intro z <;> simp

variable {a} {v : VecK K k} {i : a.C.range →ₗ[K] VecK K k}

theorem valueTests_onto (hp : a.P ≠ 0) (hi : a.C.rangeRestrict.comp i = LinearMap.id) :
    Function.Surjective (a.valueTests v i) := by
  rintro ⟨x,L,φ⟩
  obtain ⟨u,hu⟩ := a.C.range.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  obtain ⟨E,hE⟩ := (u.comp L).exists_extend
  obtain ⟨M,hM⟩ := through_dual a.P hp φ
  let T := E + (M - E.comp i).comp a.C.rangeRestrict
  have hk (z : a.C.ker) : T z = u (L z) := by
    have hz : a.C.rangeRestrict z.val = 0 := Subtype.ext z.2
    simp only [T,LinearMap.add_apply,LinearMap.comp_apply,hz,map_zero,add_zero]
    exact DFunLike.congr_fun hE z
  have hs (y : a.C.range) : T (i y) = M y := by
    have hy : a.C.rangeRestrict (i y) = y := DFunLike.congr_fun hi y
    simp [T,hy]
  let B := fieldsK.symm (assemble v x T)
  have hc (z) : fieldsK B (inc z) = T z := by simp [B]
  refine ⟨B,Prod.ext ?_ (Prod.ext (LinearMap.ext fun z => ?_) (LinearMap.ext fun y => ?_))⟩
  · change fieldsK B (aff v) = x
    simp [B]
  · change a.C.range.mkQ (fieldsK B (inc z.val)) = L z
    rw [hc,hk]
    exact DFunLike.congr_fun hu (L z)
  · change a.P (fieldsK B (inc (i y))) = φ y
    rw [hc,hs,hM]

theorem valueTests_rank (hp : a.P ≠ 0) (v : VecK K k)
    (hi : a.C.rangeRestrict.comp i = LinearMap.id) :
    rk (a.valueTests v i) = n + (finrank K a.C.ker * (n - rk a.C) + rk a.C) := by
  rw [rk_surj (valueTests_onto hp hi),finrank_prod,finrank_prod,finrank_dual,
    finrank_linearMap,Submodule.finrank_quotient,finrank_pi,Fintype.card_fin]
  rfl

variable [Algebra ℝ K]

theorem controlled_movement {D : Dir K} {u : VecK K k} (h : a.C u = 0) :
    a.dF D (inc u) ∈ a.C.range := by
  have he := a.derive_C D u
  rw [h,variation_const_zero] at he
  exact ⟨-(variation u D),by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left he.symm).symm⟩

theorem Switching.constraint_static (hs : a.Switching) (hw : a.W v = 0) (D : Dir K)
    (h : ((a.low 0).prod (variation v)) D = 0) :
    a.valueTests v i (dBlock (a.b 0) D) = 0 := by
  have h' : a.low 0 D = 0 ∧ variation v D = 0 := by simpa using h
  refine Prod.ext ?_ (Prod.ext (LinearMap.ext fun z => ?_) (LinearMap.ext fun y => ?_))
  · have he := a.derive_W D v
    rw [hw,variation_const_zero,h'.2,map_zero,add_zero] at he
    exact he.symm
  · exact (Submodule.Quotient.mk_eq_zero a.C.range).mpr
      (controlled_movement (D := D) (a := a) (u := z.val) z.2)
  · exact DFunLike.congr_fun (hs.constraint D h'.1) (i y)

theorem Switching.static_value (hs : a.Switching) (hp : a.P ≠ 0) (hw : a.W v = 0) :
    n + (finrank K a.C.ker * (n - rk a.C) + rk a.C) ≤
      loss ((a.low 0).prod (variation v)) (dBlock (a.b 0)) := by
  obtain ⟨j,hj⟩ := a.C.rangeRestrict.exists_rightInverse_of_surjective a.C.range_rangeRestrict
  rw [← valueTests_rank hp v hj]
  exact loss_constraint _ (hs.constraint_static hw)

end DataK
end Fuller.Algebraic
