module

public import Fuller.Secants
public import Fuller.Feedback

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry

variable {n k r : ℕ} {S : Set (Lift n k r)}

theorem closed_project_compact {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {C : Set B} (hc : IsCompact C) {R : Set (A × B)} (hr : IsClosed R) :
    IsClosed {x | ∃ b ∈ C, (x,b) ∈ R} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, ∀ b ∈ C, (y,b) ∉ R := by
    apply hc.eventually_forall_of_forall_eventually
    exact fun b hb => hr.isOpen_compl.mem_nhds (fun hxb => hx ⟨b,hb,hxb⟩)
  filter_upwards [h] with y hy
  rintro ⟨b,hb,hr⟩
  exact hy b hb hr

def ClosedOffZero (S : Set (Lift n k r)) : Prop :=
  IsClosed {X | X.2 = 0 ∨ X ∈ S}

theorem ClosedOffZero.project (hs : ClosedOffZero S) : IsClosed (projected S) := by
  have hh := closed_project_compact (isCompact_sphere (0 : E n →L[ℝ] ℝ) 1) hs
  convert hh using 1
  ext Y
  simp only [projected,mem_ofPred_eq,Metric.mem_sphere,dist_zero_right]
  apply exists_congr
  intro p
  by_cases h : p = 0 <;> simp [h]

theorem truncate_smooth : ContDiff ℝ ∞ (truncate : Lift n k (r+1) → Lift n k r) := by
  unfold truncate
  fun_prop

theorem velocity_smooth : ContDiff ℝ ∞
    (fun x : Lift n k (r+1) × E k => total x.1 x.2) := by
  unfold total baseVelocity value jacVelocity jac
  fun_prop

theorem ClosedOffZero.prolong (hs : ClosedOffZero S) :
    ClosedOffZero (Geometry.prolong false S) := by
  have hc : IsClosed {p : Lift n k (r+1) × E k | secants S (truncate p.1) (total p.1 p.2)} :=
    (secants_closed S).preimage
      ((truncate_smooth.continuous.comp continuous_fst).prodMk velocity_smooth.continuous)
  have hj := closed_project_compact (isCompact_closedBall (0 : E k) 1) hc
  have hz := isClosed_eq (continuous_snd (X := Jet n k (r+1))) (continuous_const (y := (0 : E n →L[ℝ] ℝ)))
  have ht := IsClosed.preimage (truncate_smooth (r := r)).continuous hs
  unfold ClosedOffZero
  convert hz.union (ht.inter hj) using 1
  ext X
  simp only [Geometry.prolong,allowed,mem_ofPred_eq,mem_union,mem_inter_iff,mem_preimage,
    Metric.mem_closedBall,dist_zero_right,Bool.false_eq_true,IsEmpty.forall_iff,and_true]
  change _ ↔ X.2 = 0 ∨ (X.2 = 0 ∨ _) ∧ _
  tauto

/-- Simultaneously rescale the covector entries of position and tangent. -/
def scale (c : ℝ) : Lift n k r →L[ℝ] Lift n k r :=
  (ContinuousLinearMap.fst ..).prod (c • ContinuousLinearMap.snd ..)

def Radial (S : Set (Lift n k r)) : Prop :=
  ∀ c : ℝ, 0 < c → MapsTo (scale c) S S

theorem truncate_scale (X : Lift n k (r+1)) (c : ℝ) :
    truncate (scale c X) = scale c (truncate X) := rfl

theorem total_scale (X : Lift n k (r+1)) (c : ℝ) (v : E k) :
    total (scale c X) v = scale c (total X v) := by
  refine Prod.ext rfl ?_
  apply ContinuousLinearMap.ext
  intro y
  change -((c • X.2) (jacVelocity X.1.2 v y)) = (c • -(X.2.comp (jacVelocity X.1.2 v))) y
  simp

theorem Radial.prolong {frames : Bool} (hs : Radial S) :
    Radial (Geometry.prolong frames S) := by
  rintro c hc X ⟨⟨hn,hf⟩,ht,v,hv,hv'⟩
  refine ⟨⟨?_,hf⟩,?_,v,hv,?_⟩
  · change c • X.2 ≠ 0
    exact smul_ne_zero hc.ne' hn
  · rw [truncate_scale]
    exact hs c hc ht
  rw [truncate_scale,total_scale]
  exact hv'.map (scale c) (hs c hc)

theorem Radial.project (hs : Radial S) {X : Lift n k r} (hx : X ∈ S) (hn : X.2 ≠ 0) :
    X.1 ∈ projected S := by
  exact ⟨NormedSpace.normalize X.2,NormedSpace.norm_normalize hn,
    hs _ (inv_pos.mpr (norm_pos_iff.mpr hn)) hx⟩

end Geometry
end Fuller
