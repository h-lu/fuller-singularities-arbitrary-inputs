module

public import Fuller.Charts
public import Fuller.Dimension
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

open Module
open scoped ENNReal

abbrev Columns (n k : ℕ) := Fin k → E n

/-- The controlled columns have no common nonzero annihilator. -/
def spanning {n k : ℕ} (A : Columns n k) : Prop :=
  ∀ p : E n →L[ℝ] ℝ, p ≠ 0 → ∃ i, p (A i) ≠ 0

variable {n k : ℕ}

theorem finrank_cotangent (n : ℕ) : finrank ℝ (E n →L[ℝ] ℝ) = n := by
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, finrank_linearMap, finrank_self,
    mul_one, finrank_euclideanSpace_fin]

theorem finrank_columns (n k : ℕ) : finrank ℝ (Columns n k) = k * n := by
  simp [Columns, finrank_pi_fintype, E]

theorem isOpen_spanning : IsOpen {A : Columns n k | spanning A} := by
  apply isOpen_iff_mem_nhds.mpr
  intro A hA
  let S := Metric.sphere (0 : E n →L[ℝ] ℝ) 1
  have h : ∀ᶠ B in 𝓝 A, ∀ p ∈ S, ∃ i, p (B i) ≠ 0 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro p hp
    have hne : p ≠ 0 := by
      intro he
      simp [he] at hp
    obtain ⟨i, hi⟩ := hA p hne
    have hc : Continuous (fun z : Columns n k × (E n →L[ℝ] ℝ) => z.2 (z.1 i)) := by
      fun_prop
    filter_upwards [hc.continuousAt.eventually_ne hi] with z hz
    exact ⟨i,hz⟩
  filter_upwards [h] with B hB
  intro p hp
  have hs : NormedSpace.normalize p ∈ S := by
    rw [show S = _ from rfl, Metric.mem_sphere, dist_zero_right, NormedSpace.norm_normalize hp]
  obtain ⟨i,hi⟩ := hB _ hs
  exact ⟨i, fun he => hi (by simp [NormedSpace.normalize, he])⟩

namespace Spanning

abbrev Domain (n k : ℕ) := Phase n × Columns n k

def incidence (k : ℕ) (b : E n) : Set (Domain n k) :=
  {x | x.1.2 b = 1 ∧ ∀ i, x.1.2 (x.2 i) = 0}

theorem codimension (b : E n) :
    dimH (incidence k b) ≤ ((n + n + k * n - (1 + k) : ℕ) : ℝ≥0∞) := by
  have h₁ : finrank ℝ (Domain n k) = n + n + k * n := by
    rw [finrank_prod, finrank_prod, finrank_cotangent, finrank_euclideanSpace_fin, finrank_columns]
  have h₂ : finrank ℝ (ℝ × (Fin k → ℝ)) = 1 + k := by
    simp [finrank_prod]
  rw [← h₁, ← h₂]
  refine dimH_le_of_local fun x hx => ?_
  let dp : Domain n k →L[ℝ] (E n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let dc (i : Fin k) : Domain n k →L[ℝ] E n :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have h₀ := (dp.hasStrictFDerivAt (x := x)).clm_apply (hasStrictFDerivAt_const b x)
  let A (i : Fin k) := (dp x).comp (dc i) + dp.flip (dc i x)
  have hA : HasStrictFDerivAt (fun y i => dp y (dc i y)) (ContinuousLinearMap.pi A) x :=
    hasStrictFDerivAt_pi.mpr fun i => dp.hasStrictFDerivAt.clm_apply (dc i).hasStrictFDerivAt
  refine level_patch (h₀.prodMk hA) ?_ ?_
  · rintro ⟨r,v⟩
    refine ⟨((0,r • x.1.2),fun i => v i • b), ?_⟩
    apply Prod.ext
    · change x.1.2 0 + (r • x.1.2) b = r
      simp [hx.1]
    · funext i
      change x.1.2 (v i • b) + (r • x.1.2) (x.2 i) = v i
      simp [hx.1, hx.2 i]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Prod.ext (hz.1.trans hx.1.symm) (funext fun i => (hz.2 i).trans (hx.2 i).symm)

theorem basis_nonzero {p : E n →L[ℝ] ℝ} (hp : p ≠ 0) :
    ∃ j : Fin n, p (EuclideanSpace.basisFun (Fin n) ℝ j) ≠ 0 := by
  by_contra! he
  apply hp
  have hz : p.toLinearMap = 0 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => he i
  ext x
  exact DFunLike.congr_fun hz x

/-- In a chart the translations of the controlled columns which cause rank
loss are a finite union of images of normalized incidence sets. -/
theorem dense_shifts (hn : 1 ≤ n) (hk : 2 * n ≤ k)
    {D : Set (E n)} {A : E n → Columns n k} (hA : DifferentiableOn ℝ A D) :
    Dense {c : Columns n k | ∀ y ∈ D, spanning (A y + c)} := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let S : Set (Domain n k) := {x | x.1.1 ∈ D} ∩ ⋃ j, incidence k (b j)
  let G := fun x : Domain n k => x.2 - A x.1.1
  have hd : DifferentiableOn ℝ G S :=
    differentiableOn_snd.sub (hA.comp (differentiableOn_fst.fst) (fun _ hx => hx.1))
  have hs : dimH S ≤ ((n + n + k * n - (1 + k) : ℕ) : ℝ≥0∞) := by
    refine (dimH_mono (inter_subset_right (s := {x : Domain n k | x.1.1 ∈ D}))).trans ?_
    rw [dimH_iUnion]
    exact iSup_le fun j => codimension (b j)
  have ht : dimH S < finrank ℝ (Columns n k) := by
    rw [finrank_columns]
    have hp : 0 < k * n := Nat.mul_pos (by omega) hn
    exact hs.trans_lt (Nat.cast_lt.mpr (by omega))
  refine (hd.dense_compl_image_of_dimH_lt_finrank ht).mono ?_
  intro c hc y hy p hp
  by_contra! ha
  obtain ⟨j, hj⟩ := basis_nonzero hp
  change p (b j) ≠ 0 at hj
  refine hc ⟨((y, (p (b j))⁻¹ • p), A y + c), ⟨hy, mem_iUnion.mpr ⟨j, ?_⟩⟩, ?_⟩
  · exact ⟨by simp [hj], fun i => by simp only [smul_apply, ha i, smul_zero]⟩
  · exact add_sub_cancel_left _ _

end Spanning

end Fuller
