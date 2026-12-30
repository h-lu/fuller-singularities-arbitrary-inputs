module

public import Fuller.Frame
public import Fuller.LocalToGlobal
public import Fuller.Cutoff
public import Fuller.Spanning
public import Fuller.OffZero

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Whitney

attribute [local instance] whitney

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

def spanCondition (n k : ℕ) : Set (E n × (Fin (k + 1) → Slot n 0)) :=
  {Z | spanning (fun i : Fin k => values Z i.succ)}

theorem spanCondition_open : IsOpen (spanCondition n k) :=
  isOpen_spanning.preimage (show Continuous fun Z : E n × (Fin (k + 1) → Slot n 0) =>
      (fun i : Fin k => values Z i.succ) from
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_values)

/-- Only the control slots are translated in the order-zero argument. -/
def constants (n k : ℕ) : Fin (k + 1) → Columns n k →ₗ[ℝ] E n → E n :=
  Fin.cases 0 fun i => ⟨⟨fun v _ => v i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem constants_smooth (i : Fin (k + 1)) (p : Columns n k) :
    ContDiff ℝ ∞ (constants n k i p) := by
  cases i using Fin.cases with
  | zero => exact contDiff_const
  | succ i => exact contDiff_const

theorem can_span [T2Space M] (hn : 1 ≤ n) (hk : 2 * n ≤ k) (B : CoreBox n M) :
    CanPerturb B 0 (spanCondition n k) := by
  let L := B.extendTuple (constants n k) constants_smooth
  refine step_of_dense_parameters L (B.extendTuple_vanish _ _) fun f => ?_
  let A := fun y i => localField B.center (f (Fin.succ (n := k) i)) y
  have hA : DifferentiableOn ℝ A (chartAt (E n) B.center).target :=
    fun y hy => differentiableWithinAt_pi.mpr fun i =>
      ((contDiffAt_localField (f i.succ) hy).differentiableAt (by simp)).differentiableWithinAt
  refine (Spanning.dense_shifts hn hk hA).mono ?_
  intro v hv x hx
  let y := chartAt (E n) B.center x
  have he : (fun i : Fin k => values (y, jets 0 B.center (f + L v) x) i.succ) = A y + v := by
    funext i
    change localField B.center (f i.succ + L v i.succ) y = _
    rw [localField_add, Pi.add_apply]
    exact congrArg (localField B.center (f i.succ) y + ·)
      (B.extendTuple_local (constants n k) constants_smooth v i.succ hx).eq_of_nhds
  change spanning (fun i : Fin k => values (y, jets 0 B.center (f + L v) x) i.succ)
  rw [he]
  exact hv y ((chartAt (E n) B.center).map_source (B.chart hx))

theorem generic_spanning [T2Space M] [SecondCountableTopology M] (hn : 1 ≤ n) (hk : 2 * n ≤ k) :
    ∃ U : Set (Fields n k M), IsOpen U ∧ Dense U ∧ ∀ f ∈ U, ∀ x : M,
      ∀ p : TangentSpace 𝓘(ℝ, E n) x →L[ℝ] ℝ, p ≠ 0 → ∃ i : Fin k, p (f i.succ x) ≠ 0 := by
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨univ, isOpen_univ, dense_univ, fun _ _ x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨C,hl,hc⟩ := CoreBox.cover n M
    obtain ⟨ho,hd⟩ := open_dense_all_cores C hl 0 (fun _ => spanCondition n k)
      (fun _ => spanCondition_open) (fun i => can_span hn hk (C i))
    refine ⟨_,ho,hd,?_⟩
    intro f hf x p hp
    obtain ⟨i,hi⟩ := hc x
    have ha := (C i).chart hi
    let a := (C i).center
    let ρ := p.comp ((trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) a).symmL ℝ x)
    have he (z : TangentSpace 𝓘(ℝ, E n) x) : ρ (components a x z) = p z :=
      congrArg p (Trivialization.symmL_continuousLinearMapAt _ ha z)
    have hnρ : ρ ≠ 0 := by
      intro hρ
      apply hp
      ext z
      rw [← he, hρ]
      rfl
    obtain ⟨j,hj⟩ := hf i x hi ρ hnρ
    refine ⟨j, fun h => hj ?_⟩
    exact (congrArg ρ (localField_chart (f j.succ) ha)).trans ((he _).trans h)

end Whitney

/-- The high-input branch of the full-product theorem, including both
exceptional sets on the closed time interval. -/
theorem high_inputs (n k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (hn : 1 ≤ n) (hk : 2 * n ≤ k) :
    letI : TopologicalSpace (Vec n M) := whitney n M
    ∃ U : Set (Fields n k M), IsOpen U ∧ Dense U ∧
      ∀ f ∈ U, ∀ T : ℝ, 0 < T → ∀ (q : ℝ → M) (p : Costate n q) (u : ℝ → E k),
        Extremal f T q p u →
        let K := bound n k
        derived (sigmaU T u) (K + 1) = ∅ ∧ derived (sigmaQ f T q) (K + 1) = ∅ ∧
        (2 * n ≤ k → switchingZeros f T p = ∅ ∧ sigmaU T u = ∅ ∧ sigmaQ f T q = ∅) := by
  let : TopologicalSpace (Vec n M) := whitney n M
  obtain ⟨U,ho,hd,hu⟩ := Whitney.generic_spanning (M := M) hn hk
  refine ⟨U,ho,hd,?_⟩
  intro f hf T hT q p u he
  have hz : switchingZeros f T p = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨ht,hs⟩
    obtain ⟨i,hi⟩ := hu f hf (q t) (p t) (he.2.1 t ht)
    exact hi (hs i)
  have hsu := (he.sigmaU_subset_switchingZeros hT).trans hz.subset
  have hsq := he.1.sigmaQ_subset.trans hsu
  exact ⟨subset_empty_iff.mp ((derived_subset _ _).trans hsu),
    subset_empty_iff.mp ((derived_subset _ _).trans hsq),
    fun _ => ⟨hz, subset_empty_iff.mp hsu, subset_empty_iff.mp hsq⟩⟩

end Fuller
