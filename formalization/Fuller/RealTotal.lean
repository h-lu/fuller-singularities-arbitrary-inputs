module

public import Fuller.RealBrackets

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

variable (X : Lift n k (r+1)) (v : E k)

theorem truncate_F : (data (truncate X)).F = (data X).F := by
  rw [DataK.F,DataK.F,truncate_b _ (by omega)]

theorem truncate_J (X : Lift n k (r+2)) : (data (truncate X)).J = (data X).J := by
  rw [DataK.J,DataK.J,truncate_b _ (by omega)]

theorem truncate_gamma (X : Lift n k (r+2)) :
    (data (truncate X)).gamma = (data X).gamma := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro z
  rw [DataK.gamma_apply,DataK.gamma_apply,truncate_J,truncate_F]
  rfl

theorem truncate_H (X : Lift n k (r+2)) : (data (truncate X)).H = (data X).H := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro z
  rw [DataK.H_apply,DataK.H_apply,truncate_gamma]

theorem data_total_q : (data (total X v)).q = (data X).W (realVec v) := (data_W X v).symm

theorem data_total_P (y : VecK ℝ n) :
    (data (total X v)).P y = -(data X).P ((data X).A (realVec v) y) := by
  obtain ⟨z,rfl⟩ := realVec.surjective y
  rw [data_A,data_P,data_P]
  rfl

theorem data_total_b (h : s < r+1) :
    (data (total X v)).b s = contract ((data X).W (realVec v)) ((data X).b (s+1)) := by
  funext i J
  rw [data_b _ h,contract_apply,data_W]
  change realVec (∑ l : Fin n, baseVelocity X.1.2 v l •
    X.1.2 i (Geometry.extra l ⟨⟨s,h⟩,J⟩)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [data_b _ (by omega),map_smul]
  rfl

theorem data_total_F :
    (data (total X v)).F = (data X).fieldRate (aff (realVec v)) := by
  apply LinearMap.ext
  intro z
  rw [DataK.F,data_total_b _ _ (by omega),contract_first,DataK.fieldRate_apply]
  rfl

theorem data_total_J (X : Lift n k (r+2)) (v : E k) :
    (data (total X v)).J = (data X).nextJ (realVec v) := by
  rw [DataK.J,data_total_b _ _ (by omega)]
  rfl

theorem data_diffGamma (X : Lift n k 2) (v : E k) (u z : VecK ℝ (k+1)) :
    (data (truncate X)).diffGamma u z (data (total X v)).P (data (total X v)).F
      (data (total X v)).J = (data X).velocityBracket u z (aff (realVec v)) := by
  rw [DataK.diffGamma,data_total_P,data_total_F,data_total_J,truncate_J,truncate_F]
  rfl

end Fuller.Algebraic
