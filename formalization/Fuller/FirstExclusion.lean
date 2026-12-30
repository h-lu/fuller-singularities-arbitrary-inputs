module

public import Fuller.FirstProjection
public import Fuller.HighInputs

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

/-- At and above the last odd threshold all switching zeros are isolated.
The stronger empty-set conclusion above the threshold uses the order-zero
argument separately. -/
theorem generic_isolated_zeros (n k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hn : 1 ≤ n) (hk : 2 * n ≤ k + 1) :
    letI : TopologicalSpace (Vec n M) := whitney n M
    ∃ U : Set (Fields n k M), IsOpen U ∧ Dense U ∧
      ∀ f ∈ U, ∀ T : ℝ, 0 < T → ∀ (q : ℝ → M) (p : Costate n q) (u : ℝ → E k),
        Extremal f T q p u → derived (switchingZeros f T p) 1 = ∅ := by
  let : TopologicalSpace (Vec n M) := whitney n M
  obtain ⟨U,ho,hd,hU⟩ := First.generic_avoidance (M := M) (First.regular_open (n := n) (k := k))
    (fun h => First.dense_regular hn hk h)
  refine ⟨U,ho,hd,?_⟩
  intro f hf T hT q p u he
  apply eq_empty_of_forall_notMem
  rintro t ⟨hacc,ht⟩
  obtain ⟨a,ha,hr⟩ := hU f hf (q t)
  exact he.not_regular hT ht hacc ha hr

/-- Boundary cases of the all-rank conclusion (equivalently, all cases
where the natural parity bound truncates to zero). -/
theorem zero_bound_cases (n k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hn : 1 ≤ n) (hk : 2 * n ≤ k + 1) :
    letI : TopologicalSpace (Vec n M) := whitney n M
    ∃ U : Set (Fields n k M), IsOpen U ∧ Dense U ∧
      ∀ f ∈ U, ∀ T : ℝ, 0 < T → ∀ (q : ℝ → M) (p : Costate n q) (u : ℝ → E k),
        Extremal f T q p u →
        let K := bound n k
        derived (sigmaU T u) (K + 1) = ∅ ∧ derived (sigmaQ f T q) (K + 1) = ∅ ∧
        (2 * n ≤ k → switchingZeros f T p = ∅ ∧ sigmaU T u = ∅ ∧ sigmaQ f T q = ∅) := by
  by_cases h : 2*n ≤ k
  · exact high_inputs n k M hn h
  let : TopologicalSpace (Vec n M) := whitney n M
  obtain ⟨U,ho,hd,hU⟩ := generic_isolated_zeros n k M hn hk
  refine ⟨U,ho,hd,?_⟩
  intro f hf T hT q p u he
  have hz := hU f hf T hT q p u he
  have hz' : derived (switchingZeros f T p) (bound n k + 1) = ∅ :=
    subset_empty_iff.mp ((derived_antitone _ (Nat.le_add_left 1 (bound n k))).trans hz.subset)
  have hu := derived_empty_of_subset (he.sigmaU_subset_switchingZeros hT) hz'
  exact ⟨hu,derived_empty_of_subset he.1.sigmaQ_subset hu,fun h' => (h h').elim⟩

end Fuller
