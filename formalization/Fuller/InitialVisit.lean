module

public import Fuller.PeakZero
public import Fuller.ChartEndpoint
public import Fuller.Returns
public import Fuller.InitialClosed

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace SwitchSystem
open Geometry
open scoped RealInnerProductSpace Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
  {S : SwitchSystem X k} {u : ℝ → E k} {γ : ℝ → X} {z : X} {v : E k}
  {a b t : ℝ}

variable {e : X → E k}

theorem endpoint_of_abs {b c r : ℝ} (he : |b| = r * |c|) : endpointEquation b c r := by
  have h := congrArg (fun x : ℝ => x^2) he
  simp only [mul_pow,sq_abs] at h
  unfold endpointEquation
  linarith only [h]

/-- The scalar endpoint condition from returns to the switching zero.
All quantifiers over field ranks are outside this argument. -/
theorem Arc.return_rates [CompleteSpace X] (h : S.Arc γ u a b)
    {T : ℝ} (ht : t ∈ derived (sigmaU T u) 1) (ht' : t ∈ uIcc a b)
    (hn : uIcc a b ∈ 𝓝[Icc 0 T] t)
    (hz : ∀ c ∈ uIcc a b, c ∈ sigmaU T u → S.h (γ c) = 0)
    (hs : ∀ᶠ z in 𝓝 (γ t), S.Simple e z) (hw : ‖S.w e (γ t)‖ ≤ 1)
    (ha : S.α e (γ t) = 0) :
    endpointEquation (S.bRate e (γ t)) (S.cRate e (γ t)) (S.ρ e (γ t)) := by
  have h₀ := hz _ ht' ht.2
  apply endpoint_of_abs
  rcases lt_trichotomy |S.bRate e (γ t)| (S.ρ e (γ t) * |S.cRate e (γ t)|) with hi|he|ho
  · have hh := h.interior_regular ht' h₀ (y_zero h₀ ha) (interior_near hs hw hi) T
    exact (no_regular_returns ht hn hz hh).elim
  · exact he
  · exfalso
    apply no_regular_returns ht hn hz
    filter_upwards [h.no_root ht' h₀ hs hw ha ho] with c hc h₁ x hx
    rw [hc h₁,uIcc_of_le le_rfl,Icc_mem_nhds_iff] at hx
    exact (lt_asymm hx.1 hx.2).elim

end SwitchSystem

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}
variable {a : M} {t : ℝ}
open Geometry SwitchSystem
open scoped RealInnerProductSpace

/-- Theorem 2.1 in the actual cotangent system, allowing dependent fields. -/
theorem Extremal.return_endpoint (he : Extremal f T q p u) (hT : 0 < T)
    (ht : t ∈ derived (sigmaU T u) 1) (ha : q t ∈ (chartAt (E n) a).source)
    {w : E k} (hw : center (liftedJet 1 f a p t) w)
    (hd : nullity (goh (liftedJet 1 f a p t)) = 1) : endpoint (liftedJet 2 f a p t) w := by
  let S := chartSystem f a
  let z := phase a p t
  change center (evalLift 1 f a z) w at hw
  change nullity (S.H z) = 1 at hd
  change endpoint (evalLift 2 f a z) w
  have hz : z.1 ∈ (chartAt (E n) a).target := (chartAt (E n) a).map_source ha
  obtain ⟨s,b,h,hn,ht',h₀⟩ := he.return_box hT ht ha
  obtain ⟨e,hs⟩ := simple_near (chartSystem_ready_near f hz) hd
  have hh := hs.self_of_nhds
  have hw' : S.w e z = w := pseudo_center hh.dim hh.unit hh.ker hw
  have hα : S.α e z = 0 := by
    change ⟪e z,drift (evalLift 1 f a z)⟫ = 0
    rw [← hw.1]
    exact kernel_orth hh.skew hh.ker _
  have hb : ‖S.w e z‖ ≤ 1 := by rw [hw']; exact hw.2.1
  apply chart_endpoint hz hs hw
  exact h.return_rates ht ht' hn h₀ hs hb hα

theorem Extremal.first_visit {frames : Bool} (hf : frames = true →
    ∀ x : M, LinearIndependent ℝ (fun i => f i x))
    (he : Extremal f T q p u) (hT : 0 < T) (ht : t ∈ derived (sigmaU T u) 1)
    (ha : q t ∈ (chartAt (E n) a).source) : liftedJet 2 f a p t ∈ initial frames := by
  obtain ⟨w,hw⟩ := he.return_center hT ht ha
  refine ⟨allowed_actual frames hf he ht.2.1 ha _,?_,w,hw,he.return_unit hT ht ha hw,
    he.return_endpoint hT ht ha hw⟩
  ext i
  exact (switching_actual f p ha _ i).trans ((he.sigmaU_subset_switchingZeros hT ht.2).2 i)

theorem Extremal.incidence_visit {frames : Bool} (hf : frames = true →
    ∀ x : M, LinearIndependent ℝ (fun i => f i x))
    (he : Extremal f T q p u) (hT : 0 < T) (m : ℕ)
    (ht : t ∈ derived (sigmaU T u) (m+1)) (ha : q t ∈ (chartAt (E n) a).source) :
    liftedJet (2+m) f a p t ∈ incidence frames m :=
  visit_incidence hf he hT (fun _ hx hy => he.first_visit hf hT hx hy) m ht ha

theorem Extremal.projected_visit (he : Extremal f T q p u) (hT : 0 < T) (m : ℕ)
    (ht : t ∈ derived (sigmaU T u) (m+1)) (ha : q t ∈ (chartAt (E n) a).source) :
    sectionJet (2+m) f a (chartAt (E n) a (q t)) ∈ projected (incidence false m) := by
  have hv := he.incidence_visit (frames := false) (by simp) hT m ht ha
  exact (incidence_radial m).project hv
    (localCostate_ne ha (he.2.1 t (derived_subset _ _ ht).1))

end Fuller
