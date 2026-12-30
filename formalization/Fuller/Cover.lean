module

public import Fuller.Model
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.ShrinkingLemma

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

/-- A compact core and a smooth cutoff identically one on a neighborhood of it.
Both the core and the closed support lie in the indicated chart. -/
structure CoreBox (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M] where
  center : M
  core : Set M
  cutoff : M → ℝ
  smooth : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ cutoff
  compact : IsCompact core
  plateau : ∀ x ∈ core, cutoff =ᶠ[𝓝 x] 1
  supported : HasCompactSupport cutoff
  inside : tsupport cutoff ⊆ (chartAt (E n) center).source

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

namespace CoreBox

def blank (x : M) : CoreBox n M where
  center := x
  core := ∅
  cutoff := 0
  smooth := contMDiff_const
  compact := isCompact_empty
  plateau := fun _ hx => hx.elim
  supported := by change IsCompact (tsupport (0 : M → ℝ)); simp
  inside := by simp

theorem core_subset (B : CoreBox n M) : B.core ⊆ tsupport B.cutoff := by
  intro x hx
  exact subset_closure (show B.cutoff x ≠ 0 by rw [(B.plateau x hx).eq_of_nhds]; exact one_ne_zero)

theorem chart (B : CoreBox n M) : B.core ⊆ (chartAt (E n) B.center).source :=
  B.core_subset.trans B.inside

theorem enumerate [Nonempty M] {ι : Type*} [Encodable ι] (B : ι → CoreBox n M)
    (hf : LocallyFinite fun i => tsupport (B i).cutoff)
    (hc : ∀ x, ∃ i, x ∈ (B i).core) :
    ∃ C : ℕ → CoreBox n M, (LocallyFinite fun i => tsupport (C i).cutoff) ∧
      ∀ x, ∃ i, x ∈ (C i).core := by
  classical
  let d : CoreBox n M := blank (Classical.arbitrary M)
  let C := fun j => Option.elim (Encodable.decode₂ ι j) d B
  have hC (i : ι) : C (Encodable.encode i) = B i := by simp [C]
  refine ⟨C, ?_, fun x => ?_⟩
  · intro x
    obtain ⟨V, hV, hfin⟩ := hf x
    refine ⟨V, hV, (hfin.image Encodable.encode).subset ?_⟩
    intro j hj
    change (tsupport (C j).cutoff ∩ V).Nonempty at hj
    cases hj' : Encodable.decode₂ ι j with
    | none => simp [C, hj', d, blank] at hj
    | some i =>
      obtain rfl := Encodable.decode₂_eq_some.mp hj'
      exact ⟨i, by rw [hC] at hj; exact hj, rfl⟩
  · obtain ⟨i, hi⟩ := hc x
    exact ⟨_, (hC i).symm ▸ hi⟩

theorem cover (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [SecondCountableTopology M] [Nonempty M] :
    ∃ C : ℕ → CoreBox n M, (LocallyFinite fun i => tsupport (C i).cutoff) ∧
      ∀ x, ∃ i, x ∈ (C i).core := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E n) M
  obtain ⟨ι, F, _⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, E n)
    (M := M) (U := fun _ => univ) isClosed_univ (fun _ _ => univ_mem)
  let : Encodable ι := F.locallyFinite.encodable fun i => (F i).nonempty_support
  let U := fun i => interior {x : M | F i x = 1}
  have hf : LocallyFinite U := F.locallyFinite.subset (by
    intro i x hx
    exact (show F i x = 1 from interior_subset hx).trans_ne one_ne_zero)
  have hc : univ ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := F.eventuallyEq_one' x hx
    exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr hi⟩
  obtain ⟨K,hcov,hcl,hsub⟩ := exists_subset_iUnion_closed_subset isClosed_univ
    (u := U) (fun _ => isOpen_interior) (fun x _ => hf.point_finite x) hc
  have hp (i) (x) (hx : x ∈ K i) : (F i : M → ℝ) =ᶠ[𝓝 x] 1 :=
    mem_interior_iff_mem_nhds.mp (hsub i hx)
  have hk (i) : IsCompact (K i) := by
    refine (F i).hasCompactSupport.of_isClosed_subset (hcl i) ?_
    exact fun x hx => subset_closure ((hp i x hx).eq_of_nhds.trans_ne one_ne_zero)
  let B : ι → CoreBox n M := fun i =>
    ⟨F.c i, K i, F i, (F i).contMDiff, hk i, hp i, (F i).hasCompactSupport,
      (F i).tsupport_subset_chartAt_source⟩
  exact enumerate B F.locallyFinite.closure fun x => mem_iUnion.mp (hcov (mem_univ x))

end CoreBox

end Fuller
