module

public import Fuller.Charts
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

open scoped RealInnerProductSpace
open NormedSpace

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}

/-- Equality in the maximum principle on the Euclidean ball away from zero. -/
theorem ball_maximizer {h v : E k} (hh : h ≠ 0) (hv : ‖v‖ ≤ 1)
    (hm : ∀ w : E k, ‖w‖ ≤ 1 → ⟪h, w⟫ ≤ ⟪h, v⟫) : v = normalize h := by
  have hw : ‖normalize h‖ = 1 := norm_normalize hh
  have ha : (1 : ℝ) ≤ ⟪normalize h, v⟫ := by
    have hin : ⟪normalize h, normalize h⟫ ≤ ⟪normalize h, v⟫ := by
      unfold NormedSpace.normalize
      rw [real_inner_smul_left, real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (hm _ hw.le) (by positivity)
    simpa [real_inner_self_eq_norm_sq, hw] using hin
  have hb : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hz : ‖normalize h - v‖ ^ 2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, hw]
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

theorem velocity_pair (f : Fields n k M) {a : M} {t : ℝ} (p : Costate n q)
    (ht : q t ∈ (chartAt (E n) a).source) (v : E k) :
    p t (velocity f v (q t)) = p t (f 0 (q t)) + ⟪switching f a (phase a p t), v⟫ := by
  simp [velocity, map_sum, PiLp.inner_apply, switching_apply f p ht,
    RCLike.inner_apply]

theorem maximizer_eq {a : M} {t : ℝ} (ht : q t ∈ (chartAt (E n) a).source)
    (hn : switching f a (phase a p t) ≠ 0) (hu : ‖u t‖ ≤ 1)
    (hm : ∀ v : E k, ‖v‖ ≤ 1 → p t (velocity f v (q t)) ≤ p t (velocity f (u t) (q t))) :
    u t = normalize (switching f a (phase a p t)) := by
  apply ball_maximizer hn hu
  intro v hv
  simpa only [velocity_pair f p ht, add_le_add_iff_left] using hm v hv

def feedback (f : Fields n k M) (a : M) (z : Phase n) : E k := normalize (switching f a z)

def regularRegion (f : Fields n k M) (a : M) : Set (Phase n) :=
  {z | z.1 ∈ (chartAt (E n) a).target ∧ switching f a z ≠ 0}

theorem regularRegion_open (f : Fields n k M) (a : M) : IsOpen (regularRegion f a) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz, hn⟩
  exact inter_mem (continuousAt_fst.preimage_mem_nhds ((chartAt (E n) a).open_target.mem_nhds hz))
    ((contDiffAt_switching f hz).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hn))

theorem contDiffAt_feedback {a : M} {z : Phase n} (hz : z ∈ regularRegion f a) :
    ContDiffAt ℝ ∞ (feedback f a) z := by
  have h := contDiffAt_switching f hz.1
  exact ((h.norm ℝ hz.2).inv (norm_ne_zero_iff.mpr hz.2)).smul h

theorem contDiffOn_feedback (f : Fields n k M) (a : M) :
    ContDiffOn ℝ ∞ (feedback f a) (regularRegion f a) :=
  fun _ hz => (contDiffAt_feedback hz).contDiffWithinAt

theorem contDiffOn_closedLoop (f : Fields n k M) (a : M) :
    ContDiffOn ℝ ∞ (fun z => flowRhs f a (feedback f a z) z) (regularRegion f a) :=
  fun _ hz => (contDiffAt_flowRhs f (contDiffAt_feedback hz) hz.1).contDiffWithinAt

end Fuller
