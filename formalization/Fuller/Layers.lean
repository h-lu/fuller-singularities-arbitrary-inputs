module

public import Fuller.Model

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}

theorem Associated.sigmaQ_subset (h : Associated f T q u) : sigmaQ f T q ⊆ sigmaU T u :=
  fun _ ht => ⟨ht.1, fun hu => ht.2 ⟨u, h, hu⟩⟩

theorem derived_succ (D : Set ℝ) (j : ℕ) :
    derived D (j + 1) = relDerivedSet (derived D j) :=
  Function.iterate_succ_apply' _ j D

theorem derived_mono {D S : Set ℝ} (h : D ⊆ S) (j : ℕ) : derived D j ⊆ derived S j := by
  induction j with
  | zero => exact h
  | succ j ih => rw [derived_succ, derived_succ]; exact relDerivedSet.monotone ih

theorem derived_antitone (D : Set ℝ) : Antitone (derived D) := by
  refine antitone_nat_of_succ_le fun j => ?_
  rw [derived_succ]
  exact relDerivedSet_subset

theorem derived_subset (D : Set ℝ) (j : ℕ) : derived D j ⊆ D :=
  derived_antitone D (Nat.zero_le j)

theorem derived_empty_of_subset {D S : Set ℝ} {j : ℕ} (h : D ⊆ S)
    (he : derived S j = ∅) : derived D j = ∅ :=
  subset_empty_iff.mp (he ▸ derived_mono h j : derived D j ⊆ ∅)

theorem eq_iUnion_layers {D : Set ℝ} {K : ℕ} (h : derived D (K + 1) = ∅) :
    D = ⋃ j ≤ K, layer D j := by
  ext t
  simp only [mem_iUnion, layer, Set.mem_sdiff]
  refine ⟨fun ht => ?_, fun ⟨j, _, hj, _⟩ => derived_subset D j hj⟩
  by_contra hn
  have hmem (i : ℕ) (hi : i ≤ K + 1) : t ∈ derived D i := by
    induction i with
    | zero => exact ht
    | succ i ih =>
      by_contra hout
      exact hn ⟨i, by omega, ih (by omega), hout⟩
  simpa [h] using hmem (K + 1) le_rfl

/-- In the frame range there is no clipping in the parity formula. -/
theorem bound_le_dimension (hk : 1 ≤ k) (hkn : k < n) : bound n k ≤ 2 * n - 3 := by
  have signed : bound n k + (k + 1 + k%2) = 2*n := by
    unfold bound
    split <;> omega
  omega

theorem frame_layers (hk : 1 ≤ k) (hkn : k < n) {D : Set ℝ} (h : derived D (bound n k + 1) = ∅) :
    derived D (bound n k + 1) = ∅ ∧ (D = ⋃ j ≤ bound n k, layer D j) ∧
    derived D (2 * n - 3 + 1) = ∅ := by
  refine ⟨h, eq_iUnion_layers h, subset_empty_iff.mp ?_⟩
  exact (derived_antitone D (Nat.succ_le_succ (bound_le_dimension hk hkn))).trans h.subset

end Fuller
