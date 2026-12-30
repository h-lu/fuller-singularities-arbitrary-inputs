module

public import Fuller.WhitneyTube
public import Fuller.Layers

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

def values (Z : E n × (Fin (k + 1) → Slot n 0)) : Fin (k+1) → E n :=
  fun i => (continuousMultilinearCurryFin0 ℝ (E n) (E n)) (Z.2 i 0)

theorem continuous_values : Continuous (values (n := n) (k := k)) := by
  exact continuous_pi fun i => (continuousMultilinearCurryFin0 ℝ (E n) (E n)).continuous.comp
    ((continuous_apply (0 : Fin 1)).comp ((continuous_apply i).comp continuous_snd))

theorem independent_coords (f : Fields n k M) {a x : M} (hx : x ∈ (chartAt (E n) a).source) :
    LinearIndependent ℝ (values (chartAt (E n) a x, jets 0 a f x)) ↔
      LinearIndependent ℝ (fun i => f i x) := by
  have hinj : Function.Injective (components a x) :=
    Function.LeftInverse.injective (g :=
      (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) a).symmL ℝ x)
      (fun y => Trivialization.symmL_continuousLinearMapAt _ hx y)
  have he : values (chartAt (E n) a x, jets 0 a f x) =
      (components a x).toLinearMap ∘ (fun i => f i x) := by
    funext i
    exact localField_chart (f i) hx
  rw [he]
  exact (components a x).toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr hinj)

/-- Pointwise independence of the entire tuple, drift included, is open in
the product of the reviewed strong Whitney topologies. -/
theorem frame_open [T2Space M] [SecondCountableTopology M] :
    IsOpen {f : Fields n k M | ∀ x, LinearIndependent ℝ (fun i => f i x)} := by
  cases isEmpty_or_nonempty M with
  | inl h => simp
  | inr h =>
    obtain ⟨C, hl, hc⟩ := CoreBox.cover n M
    let U := {Z : E n × (Fin (k+1) → Slot n 0) | LinearIndependent ℝ (values Z)}
    have ho : IsOpen U := isOpen_setOfPred_linearIndependent.preimage continuous_values
    have h' := open_section 0 (fun i => (C i).center) (hl.subset fun i => (C i).core_subset)
      (fun i => (C i).compact) (fun i => (C i).chart) (fun _ => U) (fun _ => ho)
    convert h' using 1
    ext f
    refine ⟨fun hf i x hx => (independent_coords f ((C i).chart hx)).mpr (hf x), ?_⟩
    intro hf x
    obtain ⟨i,hi⟩ := hc x
    exact (independent_coords f ((C i).chart hi)).mp (hf i x hi)

theorem frame_restriction [T2Space M] [SecondCountableTopology M]
    {S : Set (Fields n k M)} (ho : IsOpen S) (hd : Dense S) :
    IsOpen ((Subtype.val : Frame n k M → Fields n k M) ⁻¹' S) ∧
    Dense ((Subtype.val : Frame n k M → Fields n k M) ⁻¹' S) :=
  ⟨ho.preimage continuous_subtype_val, hd.preimage frame_open.isOpenMap_subtype_val⟩

end Whitney
end Fuller
