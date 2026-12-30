module

public import Fuller.RateVariation

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

open scoped Pointwise

theorem contract_comm (B : Block K n k (r+2)) (x y : VecK K n) :
    contract x (contract y B) = contract y (contract x B) := by
  funext i J
  simp only [contract_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Sym.cons_swap,smul_comm]

theorem contract_symmetric (B : Block K n k 2) (x y : VecK K n) (u : VecK K (k+1)) :
    jacsK (contract x B) u y = jacsK (contract y B) u x := by
  rw [← contract_first,← contract_first,contract_comm]

theorem drift_second {y : VecK K n} (hy : y ≠ 0) (M : MatK K n) (w : VecK K k) :
    ∃ B : Block K n k 2, jacsK (contract y B) (aff w) = M ∧
      ∀ x z, jacsK (contract x B) (inc z) = 0 := by
  obtain ⟨T,hT⟩ := contract_surjective y hy (jacsK.symm (assemble w M 0))
  let B : Block K n k 2 := fun i => if i = 0 then T i else 0
  have hz (x : VecK K n) (i : Fin k) : jacsK (contract x B) (axisK i.succ) = 0 := by
    apply ext_axes
    intro l
    rw [jacs_axis,contract_apply]
    simp [B,Fin.succ_ne_zero]
  have hf (z : VecK K (k+1)) (x) :
      jacsK (contract x B) z = z 0 • jacsK (contract x B) (axisK 0) := by
    have he := congrArg (jacsK (contract x B)) (expand z)
    simpa [map_sum,map_smul,Fin.sum_univ_succ,hz] using he.symm
  have he : jacsK (contract y B) (axisK 0) = jacsK (contract y T) (axisK 0) := by
    apply ext_axes
    intro l
    rw [jacs_axis,jacs_axis,contract_apply,contract_apply]
    simp [B]
  refine ⟨B,?_,fun x z => by rw [hf,inc_first,zero_smul]⟩
  rw [hf,aff_first,one_smul,he,hT,LinearEquiv.apply_symm_apply]
  simp [assemble,axisK_apply]

variable {a} {w e : VecK K k}

theorem topRate_onto (hp : a.P ≠ 0) (he : a.C e ≠ 0) (w : VecK K k) :
    Function.Surjective (a.topRate e w) := by
  intro φ
  obtain ⟨M,hM⟩ := through_dual a.P hp (-φ)
  obtain ⟨B,hB,hz⟩ := drift_second he M w
  refine ⟨B,LinearMap.ext fun x => ?_⟩
  rw [topRate_apply,test,F_inc,hz,contract_symmetric _ x (a.C e),hB]
  simp [hM]

variable [Algebra ℝ K]

theorem second_loss (hp : a.P ≠ 0) (he : a.C e ≠ 0) {x : VecK K n} (hx : x ≠ 0)
    (hc : ∀ Z, a.low 2 Z = 0 → a.topRate e w (dBlock (a.b 2) Z) x = 0) :
    1 ≤ a.missing 2 := by
  by_contra! hn
  obtain ⟨φ,hφ⟩ := one_at (K := K) hx
  obtain ⟨B,hB⟩ := topRate_onto hp he w φ
  obtain ⟨Z,hz,hZ⟩ := realize_all (f := a.low 2) (g := dBlock (a.b 2))
    (show a.missing 2 = 0 by omega) B
  have h := hc Z hz
  rw [hZ,hB,hφ] at h
  exact one_ne_zero h

theorem second_loss_two (hp : a.P ≠ 0) (he : a.C e ≠ 0) {x y : VecK K n}
    (hx : x ≠ 0) (hy : y ∉ K ∙ x)
    (hc : ∀ Z, a.low 2 Z = 0 → a.topRate e w (dBlock (a.b 2) Z) x = 0)
    (hc' : ∀ Z, a.low 2 Z = 0 → a.topRate e w (dBlock (a.b 2) Z) y = 0) :
    2 ≤ a.missing 2 := by
  let L := ((LinearMap.applyₗ (R := K) (M₂ := K) x).prod
    (LinearMap.applyₗ (R := K) (M₂ := K) y)).comp (a.topRate e w)
  have hs : Function.Surjective L := by
    rintro ⟨b,c⟩
    obtain ⟨φ,h₁,h₂⟩ := choose_dual hx hy b c
    obtain ⟨B,hB⟩ := topRate_onto hp he w φ
    exact ⟨B,Prod.ext (by change a.topRate e w B x = _; rw [hB,h₁])
      (by change a.topRate e w B y = _; rw [hB,h₂])⟩
  have hh : rk L = 2 := by rw [rk_surj hs,finrank_prod,finrank_self]
  exact hh.symm.trans_le (loss_constraint L fun Z hz => Prod.ext (hc Z hz) (hc' Z hz))

end DataK
end Fuller.Algebraic
