module

public import Fuller.Brackets

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
open scoped RealInnerProductSpace
open Module

variable {n k : ℕ} {frames : Bool} {c : ℝ}

theorem ker_goh_scale (X : Lift n k 1) (hc : 0 < c) :
    LinearMap.ker (goh (scale c X)).toLinearMap = LinearMap.ker (goh X).toLinearMap := by
  ext z
  simp [goh_scale,hc.ne']

theorem center_scale {X : Lift n k 1} {w : E k} (hw : center X w) (hc : 0 < c) :
    center (scale c X) w := by
  refine ⟨by rw [goh_scale,smul_apply,hw.1,drift_scale],hw.2.1,fun z hz => hw.2.2 z ?_⟩
  simpa [goh_scale,hc.ne'] using hz

theorem endpoint_scale {X : Lift n k 2} {w : E k} (hw : endpoint X w) (c : ℝ) :
    endpoint (scale c X) w := by
  obtain ⟨e,he,hk,ha,h⟩ := hw
  refine ⟨e,he,?_,?_,?_⟩
  · simp [truncate_scale,goh_scale,hk]
  · simp [truncate_scale,drift_scale,real_inner_smul_right,ha]
  · simp only [endpointEquation,alphaRate_scale] at h ⊢
    linear_combination c^2 * h

theorem initial_radial : Radial (initial (n := n) (k := k) frames) := by
  rintro c hc X ⟨⟨hn,hf⟩,hs,w,hw,hu,he⟩
  refine ⟨⟨?_,hf⟩,?_,w,?_,?_,?_⟩
  · change c • X.2 ≠ 0
    exact smul_ne_zero hc.ne' hn
  · rw [switching_scale,hs,smul_zero]
  · rw [truncate_scale]
    exact center_scale hw hc
  · rw [truncate_scale,ker_goh_scale _ hc]
    exact hu
  · intro hd
    apply endpoint_scale
    apply he
    rw [truncate_scale,ker_goh_scale _ hc] at hd
    exact hd

theorem incidence_radial (m : ℕ) : Radial (incidence (n := n) (k := k) frames m) := by
  induction m with
  | zero => exact initial_radial
  | succ m ih => exact ih.prolong

theorem projected_incidence_closed_of_initial (h : ClosedOffZero (initial (n := n) (k := k) false))
    (m : ℕ) : IsClosed (projected (incidence (n := n) (k := k) false m)) := by
  apply ClosedOffZero.project
  induction m with
  | zero => exact h
  | succ m ih => exact ih.prolong

end Geometry
end Fuller
