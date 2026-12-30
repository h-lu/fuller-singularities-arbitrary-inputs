module

public import Fuller.ClosedTests

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
open scoped RealInnerProductSpace

variable {n k : ℕ} {H : E k →L[ℝ] E k} {e : E k}

theorem nullity_zero_open :
    IsOpen {X : Lift n k 2 | nullity (goh (truncate X)) = 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro X hX
  have hi := invertible_iff_nullity.mpr (show nullity (goh (truncate X)) = 0 from hX)
  filter_upwards [((goh_smooth.comp truncate_smooth).continuous.continuousAt (x := X)).eventually
    hi.eventually_nhds] with y hy
  exact invertible_iff_nullity.mp hy

theorem nullity_one_open :
    IsOpen {X : Lift n k 2 | nullity (goh (truncate X)) = 1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro X hX
  have hi := near_nullity_one (goh_skew (truncate X)) hX
  filter_upwards [((goh_smooth.comp truncate_smooth).continuous.continuousAt (x := X)).eventually
    hi] with y hy
  exact hy (goh_skew _)

theorem closed_guard {T : Type*} [TopologicalSpace T] {U C : Set T} (hu : IsOpen U)
    (hc : IsClosed C) : IsClosed {x | x ∈ U → x ∈ C} := by
  convert hu.isClosed_compl.union hc using 1
  ext
  simp [imp_iff_not_or]

theorem initial_closed : ClosedOffZero (initial (n := n) (k := k) false) := by
  have h0 := closed_guard nullity_zero_open
    (test_closed (n := n) (isCompact_sphere (0 : E k) 1))
  have h1 := closed_guard nullity_one_open (axisCase_closed (n := n) (k := k))
  have h2 := test_closed (n := n) (isCompact_closedBall (0 : E k) 1)
  have h3 := isClosed_eq (switching_smooth (n := n) (k := k) (r := 2)).continuous
    (continuous_const (y := 0))
  have hp : IsClosed {X : Lift n k 2 | X.2 = 0} := isClosed_eq continuous_snd continuous_const
  unfold ClosedOffZero
  convert hp.union (h3.inter (h2.inter (h0.inter h1))) using 1
  ext X
  simp only [mem_ofPred_eq,mem_union,mem_inter_iff,Metric.mem_sphere,Metric.mem_closedBall,
    dist_zero_right]
  by_cases hn : X.2 = 0
  · exact iff_of_true (Or.inl hn) (Or.inl hn)
  rw [or_iff_right hn,or_iff_right hn]
  constructor
  · rintro ⟨_,hz,w,hw,hu,he⟩
    exact ⟨hz,⟨w,hw.2.1,hw.1⟩,fun h => ⟨w,hu h,hw.1⟩,
      fun h => (axisCase_iff h).mpr ⟨w,hw,he h⟩⟩
  · rintro ⟨hz,⟨v,hv,hv'⟩,hu,he⟩
    obtain ⟨w,hw⟩ := center_exists hv hv'
    refine ⟨⟨hn,by simp⟩,hz,w,hw,?_,?_⟩
    · intro h
      obtain ⟨v',hv₁,hv₂⟩ := hu h
      have hh := invertible_iff_nullity.mpr h
      exact (congrArg norm (hh.injective (hw.1.trans hv₂.symm))).trans hv₁
    · intro h
      obtain ⟨v',hv₁,hv₂⟩ := (axisCase_iff h).mp (he h)
      exact center_unique hv₁ hw ▸ hv₂

theorem projected_incidence_closed (m : ℕ) :
    IsClosed (projected (incidence (n := n) (k := k) false m)) :=
  projected_incidence_closed_of_initial initial_closed m

end Geometry
end Fuller
