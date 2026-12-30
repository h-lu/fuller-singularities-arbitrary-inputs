module

public import Fuller.CriticalDimension

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace First
variable {n k : ℕ}

def speed (Z : Data n k) (v : E k) : E n :=
  Z.1 0 + ∑ i : Fin k, v i • Z.1 i.succ

def covelocity (Z : Data n k) (p : E n →L[ℝ] ℝ) (v : E k) : E n →L[ℝ] ℝ :=
  -p.comp (Z.2 0 + ∑ i : Fin k, v i • Z.2 i.succ)

def compatible (Z : Data n k) (p : E n →L[ℝ] ℝ) (v : E k) : Prop :=
  (∀ i : Fin k, p (Z.1 i.succ) = 0) ∧
    ∀ i : Fin k, covelocity Z p v (Z.1 i.succ) + p (Z.2 i.succ (speed Z v)) = 0

def regular (n k : ℕ) : Set (Data n k) :=
  {Z | ∀ p : E n →L[ℝ] ℝ, ‖p‖ = 1 → ∀ v : E k, ‖v‖ ≤ 1 → ¬compatible Z p v}

theorem compatible_closed :
    IsClosed {x : Data n k × ((E n →L[ℝ] ℝ) × E k) | compatible x.1 x.2.1 x.2.2} := by
  simp only [compatible, Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  · apply isClosed_iInter
    intro i
    refine isClosed_eq ?_ continuous_const
    unfold covelocity speed
    simp only [neg_apply, ContinuousLinearMap.comp_apply]
    fun_prop

theorem regular_open : IsOpen (regular n k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Z hZ
  let S := Metric.sphere (0 : E n →L[ℝ] ℝ) 1 ×ˢ Metric.closedBall (0 : E k) 1
  have hs : IsCompact S := (isCompact_sphere ..).prod (isCompact_closedBall ..)
  have hh : ∀ᶠ Y in 𝓝 Z, ∀ x ∈ S, ¬ compatible Y x.1 x.2 := by
    apply hs.eventually_forall_of_forall_eventually
    intro x hx
    exact compatible_closed.isOpen_compl.mem_nhds
      (show ¬ compatible Z x.1 x.2 from hZ x.1 (by simpa using hx.1) x.2 (by simpa using hx.2))
  filter_upwards [hh] with Y hY p hp v hv
  exact hY (p,v) ⟨by simpa using hp, by simpa using hv⟩

theorem normalize_compatibility {Z : Data n k} {p : E n →L[ℝ] ℝ} {v : E k} {b : E n}
    (h : compatible Z p v) (hb : p b ≠ 0) (y : E n) :
    (∃ r, ((y,r), Z) ∈ baseIncidence k b) ∨
    (∃ r w d, (((y,r), Z),w,d) ∈ movingIncidence k b) := by
  let α := (p b)⁻¹
  let r := α • p
  have hr : r b = 1 := by simp [r,α,hb]
  have hc (i : Fin k) : r (Z.1 i.succ) = 0 := by simp [r,h.1 i]
  by_cases hz : p (Z.1 0) = 0
  · left
    refine ⟨r, hr, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => change r (Z.1 0) = 0; simp [r,hz]
    | succ i => exact hc i
  right
  let W := speed Z v
  let D := covelocity Z p v
  have hs : r W ≠ 0 := by
    have he : r W = r (Z.1 0) := by simp [W,speed,map_sum,hc]
    rw [he]
    simp [r, α, hb, hz]
  let β := (r W)⁻¹
  let d := (β * α) • D - ((β * α) * D b) • r
  refine ⟨r, β • W, d, hr, ?_, ?_, hc, ?_⟩
  · change r (β • W) = 1
    simp [β,hs]
  · change d b = 0
    simp [d, hr]
  · intro i
    change d (Z.1 i.succ) + r (Z.2 i.succ (β • W)) = 0
    have h' : D (Z.1 i.succ) + p (Z.2 i.succ W) = 0 := h.2 i
    simp only [d, sub_apply, smul_apply, smul_eq_mul, hc, mul_zero, sub_zero,
      map_smul]
    change β * α * D (Z.1 i.succ) + β * (α * p (Z.2 i.succ W)) = 0
    rw [← mul_assoc, ← mul_add, h', mul_zero]

theorem compatibility_excluded {Z : Data n k} (hZ : Z ∈ regular n k)
    {p : E n →L[ℝ] ℝ} {v : E k} (hp : p ≠ 0) (hv : ‖v‖ ≤ 1) : ¬ compatible Z p v := by
  intro h
  apply hZ (NormedSpace.normalize p) (NormedSpace.norm_normalize hp) v hv
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp [NormedSpace.normalize, h.1 i]
  · have he := h.2 i
    simp only [covelocity, neg_apply, ContinuousLinearMap.comp_apply] at he
    simp only [covelocity, NormedSpace.normalize, neg_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ← smul_neg, ← smul_add, he, smul_zero]

end First
end Fuller
