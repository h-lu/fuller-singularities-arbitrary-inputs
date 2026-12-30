module

public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
noncomputable section
open Module TopologicalSpace Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Fuller

set_option autoImplicit false

variable {X Y : Type*}

/-- Local upper bounds on a subspace pass to the whole set by second countability. -/
theorem dimH_le_of_local [MetricSpace X] [SecondCountableTopology X] {s : Set X} {d : ℝ≥0∞}
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, dimH t ≤ d) : dimH s ≤ d := by
  choose! t ht hd using h
  obtain ⟨u, hus, hct, hc⟩ := countable_cover_nhdsWithin ht
  refine (dimH_mono hc).trans ?_
  rw [dimH_bUnion hct]
  exact iSup₂_le fun x hx => hd x (hus hx)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem dimH_le_finrank (s : Set X) : dimH s ≤ finrank ℝ X :=
  (dimH_mono (subset_univ s)).trans_eq (Real.dimH_univ_eq_finrank X)

omit [FiniteDimensional ℝ Y] in
theorem finrank_ker_of_surj (L : X →L[ℝ] Y) (hL : Function.Surjective L) :
    finrank ℝ L.ker = finrank ℝ X - finrank ℝ Y := by
  have he := L.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top] at he
  change finrank ℝ Y + finrank ℝ L.ker = finrank ℝ X at he
  omega

/-- Near a regular point the level set is parametrized by the kernel.
Strict differentiability of the implicit map at zero gives a Lipschitz patch. -/
theorem level_patch {s : Set X} {x : X} {F : X → Y} {L : X →L[ℝ] Y}
    (hd : HasStrictFDerivAt F L x) (hL : Function.Surjective L)
    (he : ∀ᶠ z in 𝓝[s] x, F z = F x) :
    ∃ t ∈ 𝓝[s] x, dimH t ≤ ((finrank ℝ X - finrank ℝ Y : ℕ) : ℝ≥0∞) := by
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr hL
  let e := hd.implicitToOpenPartialHomeomorph F L hr
  let g := hd.implicitFunction F L hr (F x)
  obtain ⟨K, U, hU, hg⟩ := (hd.to_implicitFunction hr).exists_lipschitzOnWith
  have ht : Tendsto (fun y => (e y).2) (𝓝 x) (𝓝 (0 : L.ker)) := by
    have H := (e.continuousAt (hd.mem_implicitToOpenPartialHomeomorph_source hr)).snd
    have h0 : (e x).2 = 0 := congrArg Prod.snd (hd.implicitToOpenPartialHomeomorph_self hr)
    exact h0 ▸ H
  refine ⟨g '' U, ?_, hg.dimH_image_le.trans ((dimH_le_finrank U).trans_eq ?_)⟩
  · filter_upwards [he, mem_nhdsWithin_of_mem_nhds (ht hU),
      mem_nhdsWithin_of_mem_nhds (hd.eq_implicitFunction hr)] with z hz hu heq
    refine ⟨(e z).2, hu, ?_⟩
    rw [hz] at heq
    exact heq
  · rw [finrank_ker_of_surj _ hL]

/-- The equations and pivot coordinates may differ from point to point. -/
theorem dimH_le_of_equations {s : Set X}
    (h : ∀ x ∈ s, ∃ (F : X → Y) (L : X →L[ℝ] Y),
      HasStrictFDerivAt F L x ∧ Function.Surjective L ∧ (∀ᶠ z in 𝓝[s] x, F z = F x)) :
    dimH s ≤ ((finrank ℝ X - finrank ℝ Y : ℕ) : ℝ≥0∞) := by
  refine dimH_le_of_local fun x hx => ?_
  obtain ⟨_, _, hd, hs, he⟩ := h x hx
  exact level_patch hd hs he

end Fuller
