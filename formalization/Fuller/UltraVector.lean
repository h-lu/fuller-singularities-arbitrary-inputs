module

public import Fuller.Ultra
public import Fuller.Center

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {I ι : Type} {n k : ℕ} (U : Ultrafilter I)

theorem values_eq [Finite ι] {f g : I → ι → ℝ} :
    values U f = values U g ↔ ∀ᶠ i in (U : Filter I), f i = g i := by
  rw [funext_iff]
  simp only [values,atU_eq,funext_iff,eventually_all]

theorem values_eq_zero [Finite ι] {f : I → ι → ℝ} :
    values U f = 0 ↔ ∀ᶠ i in (U : Filter I), f i = 0 := values_eq U (g := fun _ => 0)

theorem values_ne_zero [Finite ι] {f : I → ι → ℝ} :
    values U f ≠ 0 ↔ ∀ᶠ i in (U : Filter I), f i ≠ 0 :=
  (not_congr (values_eq_zero U)).trans Ultrafilter.eventually_not.symm

theorem values_surj (x : ι → Ultra U) : ∃ f : I → ι → ℝ, values U f = x := by
  have h (j : ι) : ∃ z : I → ℝ, atU U z = x j :=
    Germ.inductionOn (x j) fun z => ⟨z,rfl⟩
  choose f hf using h
  exact ⟨fun i j => f j i,funext hf⟩

theorem values_add (x y : I → ι → ℝ) :
    values U (fun i => x i + y i) = values U x + values U y := rfl

theorem values_sub (x y : I → ι → ℝ) :
    values U (fun i => x i - y i) = values U x - values U y := rfl

theorem values_smul (c : I → ℝ) (x : I → ι → ℝ) :
    values U (fun i => c i • x i) = atU U c • values U x := rfl

theorem values_sum {α : Type} (s : Finset α) (x : I → α → ι → ℝ) :
    values U (fun i => ∑ j ∈ s, x i j) = ∑ j ∈ s, values U (fun i => x i j) := by
  funext l
  simp only [values,Finset.sum_apply,atU_sum]

theorem values_inc (z : I → VecK ℝ k) :
    values U (fun i => inc (z i)) = inc (values U z) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem values_aff (v : I → VecK ℝ k) :
    values U (fun i => aff (v i)) = aff (values U v) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem atU_row (p x : I → VecK ℝ n) :
    atU U (fun i => row (p i) (x i)) = row (values U p) (values U x) := by
  simp only [row_apply,atU_sum,atU_mul,values]

theorem values_sphere (v : I → VecK ℝ k) :
    OnSphere (values U v) ↔ ∀ᶠ i in (U : Filter I), OnSphere (v i) := by
  rw [OnSphere,← atU_row]
  exact atU_eq U (g := fun _ => 1)

theorem values_cols (b : I → Fin k → VecK ℝ n) (v : I → VecK ℝ k) :
    values U (fun i => cols (b i) (v i)) =
      cols (fun j => values U (fun i => b i j)) (values U v) := by
  rw [cols_apply]
  simp only [cols_apply,values_sum,values_smul]
  rfl

end Fuller.Algebraic
