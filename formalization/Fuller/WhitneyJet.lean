module

public import Fuller.Charts
public import Fuller.Cover
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Whitney

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {a x : M}

/-- All derivatives in one slot up to a single globally fixed order. -/
abbrev Slot (n r : ℕ) :=
  (j : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin j.val => E n) (E n)

def slot (r : ℕ) (a : M) (f : Vec n M) (x : M) : Slot n r :=
  fun j => iteratedFDeriv ℝ j.val (localField a f) (chartAt (E n) a x)

def jets (r : ℕ) (a : M) (f : Fields n k M) (x : M) :
    Fin (k + 1) → Slot n r := fun i => slot r a (f i) x

theorem localField_add (f g : Vec n M) (a : M) :
    localField a (f + g) = localField a f + localField a g := by
  ext y : 1
  simp [localField]

theorem localField_smul (c : ℝ) (f : Vec n M) (a : M) :
    localField a (c • f) = c • localField a f := by
  ext y : 1
  simp [localField]

theorem slot_add (r : ℕ) (hx : x ∈ (chartAt (E n) a).source) (f g : Vec n M) :
    slot r a (f + g) x = slot r a f x + slot r a g x := by
  funext j
  have hy := (chartAt (E n) a).map_source hx
  unfold slot
  rw [localField_add]
  exact iteratedFDeriv_add_apply ((contDiffAt_localField f hy).of_le (by simp))
    ((contDiffAt_localField g hy).of_le (by simp))

theorem slot_smul (r : ℕ) (hx : x ∈ (chartAt (E n) a).source) (c : ℝ) (f : Vec n M) :
    slot r a (c • f) x = c • slot r a f x := by
  funext j
  have hy := (chartAt (E n) a).map_source hx
  unfold slot
  rw [localField_smul]
  exact iteratedFDeriv_const_smul_apply ((contDiffAt_localField f hy).of_le (by simp))

def slotLinear (r : ℕ) (a x : M) (hx : x ∈ (chartAt (E n) a).source) :
    Vec n M →ₗ[ℝ] Slot n r where
  toFun f := slot r a f x
  map_add' := slot_add r hx
  map_smul' c f := slot_smul r hx c f

theorem slot_continuous (r : ℕ) (f : Vec n M) (hx : x ∈ (chartAt (E n) a).source) :
    ContinuousAt (slot r a f) x := by
  refine continuousAt_pi.mpr fun j => ?_
  have hy := (chartAt (E n) a).map_source hx
  exact ((contDiffAt_localField f hy).continuousAt_iteratedFDeriv (k := j.val) (by simp)).comp
    ((chartAt (E n) a).continuousAt hx)

theorem jets_continuous (r : ℕ) (f : Fields n k M) (hx : x ∈ (chartAt (E n) a).source) :
    ContinuousAt (jets r a f) x :=
  continuousAt_pi.mpr fun i => slot_continuous r (f i) hx

theorem slot_congr {f g : Vec n M} (hx : x ∈ (chartAt (E n) a).source)
    (h : ∀ᶠ y in 𝓝 x, f y = g y) (r : ℕ) : slot r a f x = slot r a g x := by
  have ha : Tendsto (chartAt (E n) a).symm (𝓝 (chartAt (E n) a x)) (𝓝 x) := by
    simpa only [(chartAt (E n) a).left_inv hx] using
      ((chartAt (E n) a).continuousAt_symm ((chartAt (E n) a).map_source hx)).tendsto
  have hfg : localField a f =ᶠ[𝓝 (chartAt (E n) a x)] localField a g := by
    filter_upwards [ha.eventually h] with y hy
    simp only [localField, hy]
  exact funext fun j => (hfg.iteratedFDeriv ℝ j.val).eq_of_nhds

theorem slot_dist_lt {f g : Vec n M} {r : ℕ} {ε : ℝ} (he : 0 < ε) :
    dist (slot r a f x) (slot r a g x) < ε ↔
      ∀ j : ℕ, j ≤ r →
        ‖iteratedFDeriv ℝ j (localField a f) (chartAt (E n) a x) -
          iteratedFDeriv ℝ j (localField a g) (chartAt (E n) a x)‖ < ε := by
  rw [dist_pi_lt_iff he]
  simp only [slot, dist_eq_norm]
  exact ⟨fun h j hj => h ⟨j, Nat.lt_succ_iff.mpr hj⟩, fun h j => h j.val (Nat.le_of_lt_succ j.isLt)⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Joint continuity of a linear perturbation, in any chart and any finite order. -/
theorem continuous_slot_perturb (r : ℕ) (f : Vec n M) (L : P →ₗ[ℝ] Vec n M)
    (hx : x ∈ (chartAt (E n) a).source) (v : P) :
    ContinuousAt (fun z : P × M => slot r a (f + L z.1) z.2) (v,x) := by
  classical
  let D : M → P →L[ℝ] Slot n r := fun y =>
    if h : y ∈ (chartAt (E n) a).source then
      LinearMap.toContinuousLinearMap ((slotLinear r a y h).comp L) else 0
  have hd (y : M) (hy : y ∈ (chartAt (E n) a).source) (p : P) : D y p = slot r a (L p) y := by
    unfold D
    rw [dite_eq_left hy]
    rfl
  have hD : ContinuousAt D x := by
    rw [continuousAt_clm_apply]
    intro p
    apply (slot_continuous r (L p) hx).congr
    filter_upwards [(chartAt (E n) a).open_source.mem_nhds hx] with y hy
    exact (hd y hy p).symm
  have hc := ((slot_continuous r f hx).comp (continuousAt_snd (p := (v,x)))).add
    ((hD.comp (continuousAt_snd (p := (v,x)))).clm_apply continuousAt_fst)
  apply hc.congr
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((chartAt (E n) a).open_source.mem_nhds hx)] with z hz
  exact ((congrArg (slot r a f z.2 + ·) (hd z.2 hz z.1))).trans (slot_add r hz _ _).symm

end Whitney

end Fuller
