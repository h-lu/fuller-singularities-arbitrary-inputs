module

public import Fuller.UltraVector
public import Fuller.AlgebraicDrop

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {I : Type} {n k r : ℕ} (U : Ultrafilter I)

def blockU (B : I → Block ℝ n k r) : Block (Ultra U) n k r :=
  fun j J => values U (fun i => B i j J)

def dataU (a : I → DataK ℝ n k) : DataK (Ultra U) n k :=
  ⟨values U (fun i => (a i).q), values U (fun i => (a i).p),
    fun j => blockU U (fun i => (a i).b j)⟩

theorem blockU_contract (B : I → Block ℝ n k (r+1)) (W : I → VecK ℝ n) :
    blockU U (fun i => contract (W i) (B i)) = contract (values U W) (blockU U B) := by
  funext j J
  simp only [blockU,contract_apply,values_sum,values_smul]
  rfl

theorem values_fields (B : I → Block ℝ n k 0) (v : I → VecK ℝ (k+1)) :
    values U (fun i => fieldsK (B i) (v i)) = fieldsK (blockU U B) (values U v) := by
  simp only [fieldsK_cols,values_cols,blockU]

theorem values_jacs (B : I → Block ℝ n k 1) (v : I → VecK ℝ (k+1)) (x : I → VecK ℝ n) :
    values U (fun i => jacsK (B i) (v i) (x i)) =
      jacsK (blockU U B) (values U v) (values U x) := by
  simp only [jac_sum,values_sum,values_smul,jacsK_cols,cols_axis,values_cols]
  rfl

variable (a : I → DataK ℝ n k)

theorem values_F (v : I → VecK ℝ (k+1)) :
    values U (fun i => (a i).F (v i)) = (dataU U a).F (values U v) :=
  values_fields U (fun i => (a i).b 0) v

theorem values_C (z : I → VecK ℝ k) :
    values U (fun i => (a i).C (z i)) = (dataU U a).C (values U z) := by
  simp only [← DataK.F_inc,values_F,values_inc]

theorem values_W (v : I → VecK ℝ k) :
    values U (fun i => (a i).W (v i)) = (dataU U a).W (values U v) := by
  simp only [DataK.W,values_F,values_aff]

theorem values_J (u : I → VecK ℝ (k+1)) (x : I → VecK ℝ n) :
    values U (fun i => (a i).J (u i) (x i)) = (dataU U a).J (values U u) (values U x) :=
  values_jacs U (fun i => (a i).b 1) u x

theorem values_A (v : I → VecK ℝ k) (x : I → VecK ℝ n) :
    values U (fun i => (a i).A (v i) (x i)) = (dataU U a).A (values U v) (values U x) := by
  simp only [DataK.A,values_J,values_aff]

theorem atU_P (x : I → VecK ℝ n) :
    atU U (fun i => (a i).P (x i)) = (dataU U a).P (values U x) :=
  atU_row U (fun i => (a i).p) _

theorem atU_gamma (u z : I → VecK ℝ (k+1)) :
    atU U (fun i => (a i).gamma (u i) (z i)) =
      (dataU U a).gamma (values U u) (values U z) := by
  simp only [DataK.gamma_apply,atU_P,values_sub,values_J,values_F]

theorem atU_velocityBracket (u z t : I → VecK ℝ (k+1)) :
    atU U (fun i => (a i).velocityBracket (u i) (z i) (t i)) =
      (dataU U a).velocityBracket (values U u) (values U z) (values U t) := by
  simp only [DataK.velocityBracket_apply,atU_add,atU_neg,atU_P,values_add,values_sub,
    values_J,values_jacs,blockU_contract,values_F]
  rfl

theorem atU_rate (e w v : I → VecK ℝ k) :
    atU U (fun i => (a i).rate (e i) (w i) (v i)) =
      (dataU U a).rate (values U e) (values U w) (values U v) := by
  change atU U (fun i => (a i).velocityBracket (aff (w i)) (inc (e i)) (aff (v i))) = _
  rw [atU_velocityBracket,values_aff,values_inc,values_aff]
  rfl

end Fuller.Algebraic
