module

public import Fuller.FirstExclusion
public import Fuller.GenericJet
public import Fuller.InitialVisit
public import Fuller.ProjectCount

/-!
# Generic Fuller order in the independent frame and the full product

Both declarations have the exact reviewed types. The full-product proof
comes first so the restriction to the open frame space uses the same value
of the bound. The model and coordinate definitions are isolated from the
frozen statement file in `Fuller.Model` and `Fuller.Geometry`.
-/

@[expose] public section
noncomputable section

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal

namespace Fuller

set_option autoImplicit false

/-- Theorem 5.1, including the high-input assertion for the entire interval. -/
theorem theorem_5_1.{u_2} (n k : ℕ) (M : Type u_2) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    letI : TopologicalSpace (Vec n M) := whitney n M
    ∃ U : Set (Fields n k M), IsOpen U ∧ Dense U ∧
      ∀ f ∈ U, ∀ T : ℝ, 0 < T → ∀ (q : ℝ → M) (p : Costate n q) (u : ℝ → E k),
        Extremal f T q p u →
        let K := bound n k
        derived (sigmaU T u) (K + 1) = ∅ ∧ derived (sigmaQ f T q) (K + 1) = ∅ ∧
        (2 * n ≤ k → switchingZeros f T p = ∅ ∧ sigmaU T u = ∅ ∧ sigmaQ f T q = ∅) := by
  by_cases hhigh : 2*n ≤ k+1
  · exact zero_bound_cases n k M hn hhigh
  let : TopologicalSpace (Vec n M) := whitney n M
  have hd := Algebraic.incidence_dimension hn hk (by omega)
  obtain ⟨U,ho,hU,ha⟩ := Geometry.generic_avoidance (M := M)
    (Geometry.projected_incidence_closed _) hd
  refine ⟨U,ho,hU,?_⟩
  intro f hf T hT q p u he
  have hu : derived (sigmaU T u) (bound n k + 1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨a,ha',hmiss⟩ := ha f hf (q t)
    exact hmiss (he.projected_visit hT _ ht ha')
  exact ⟨hu,derived_empty_of_subset he.1.sigmaQ_subset hu,fun h => (hhigh (by omega)).elim⟩

/-- Theorem 1.1, including the exact layers and the dimension-only consequence. -/
theorem theorem_1_1.{u_2} (n k : ℕ) (M : Type u_2) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    letI : TopologicalSpace (Vec n M) := whitney n M
    ∃ U : Set (Frame n k M), IsOpen U ∧ Dense U ∧
      ∀ f ∈ U, ∀ T : ℝ, 0 < T → ∀ (q : ℝ → M) (p : Costate n q) (u : ℝ → E k),
        Extremal f.val T q p u →
        let D := sigmaQ f.val T q
        let K := bound n k
        derived D (K + 1) = ∅ ∧ (D = ⋃ j ≤ K, layer D j) ∧
        derived D (2 * n - 3 + 1) = ∅ := by
  let : TopologicalSpace (Vec n M) := whitney n M
  obtain ⟨U,ho,hd,hU⟩ := theorem_5_1 n k M hn hk
  obtain ⟨ho',hd'⟩ := Whitney.frame_restriction ho hd
  refine ⟨_,ho',hd',?_⟩
  intro f hf T hT q p u he
  exact frame_layers hk hkn (hU f.val hf T hT q p u he).2.1

end Fuller
