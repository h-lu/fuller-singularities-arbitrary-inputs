module

public import Fuller.ReturnFilter

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}

variable {a : M} {t : ℝ} {D : Set ℝ}

theorem fderiv_localVelocity (f : Fields n k M) (v : E k) {y : E n}
    (hy : y ∈ (chartAt (E n) a).target) :
    fderiv ℝ (localVelocity f a v) y = fderiv ℝ (localField a (f 0)) y +
      ∑ i : Fin k, v i • fderiv ℝ (localField a (f i.succ)) y := by
  have h (i : Fin (k+1)) :=
    ((contDiffAt_localField (f i) hy).differentiableAt (by simp)).hasFDerivAt
  exact ((h 0).add (HasFDerivAt.fun_sum (A := fun i : Fin k => v i • localField a (f i.succ))
    (A' := fun i => v i • fderiv ℝ (localField a (f i.succ)) y)
    fun i _ => (h i.succ).const_smul (v i))).fderiv

theorem contDiffAt_phaseFlow (f : Fields n k M) {z : Phase n}
    (hz : z.1 ∈ (chartAt (E n) a).target) (v : E k) :
    ContDiffAt ℝ ∞ (fun w : Phase n × E k => flowRhs f a w.2 w.1) (z,v) := by
  let W : Phase n × E k → E n := fun w => w.1.1
  let P : Phase n × E k → E n →L[ℝ] ℝ := fun w => w.1.2
  have hw : ContDiffAt ℝ ∞ W (z,v) := contDiffAt_fst.fst
  have hp : ContDiffAt ℝ ∞ P (z,v) := contDiffAt_fst.snd
  have hd : ContDiffAt ℝ ∞ (fun w : Phase n × E k => fderiv ℝ (localVelocity f a w.2) (W w)) (z,v) := by
    refine ContDiffAt.fderiv (m := ∞) (n := ∞)
      (f := fun w : Phase n × E k => localVelocity f a w.2) (g := W) ?_ hw (by simp)
    exact contDiffAt_velocity f contDiffAt_fst.snd contDiffAt_snd hz
  exact (contDiffAt_velocity f contDiffAt_snd hw hz).prodMk (hp.clm_comp hd).neg

/-- The contribution of a single column to the Hamiltonian vector field. -/
def phaseColumn (a : M) (g : Vec n M) (z : Phase n) : Phase n :=
  (localField a g z.1, -z.2.comp (fderiv ℝ (localField a g) z.1))

def linearMix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Fin k → X) :
    E k →L[ℝ] X := ∑ i, (EuclideanSpace.proj i).smulRight (A i)

theorem linearMix_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Fin k → X) (v : E k) : linearMix A v = ∑ i, v i • A i := by
  rw [linearMix, sum_apply]
  rfl

theorem flowRhs_affine (f : Fields n k M) {z : Phase n}
    (hz : z.1 ∈ (chartAt (E n) a).target) (v : E k) :
    flowRhs f a v z = phaseColumn a (f 0) z +
      linearMix (fun i : Fin k => phaseColumn a (f i.succ) z) v := by
  rw [linearMix_apply]
  apply Prod.ext
  · simp [flowRhs, phaseColumn, localVelocity, Prod.fst_sum]
  · ext x
    simp [flowRhs, phaseColumn, Prod.snd_sum, fderiv_localVelocity f v hz, map_sum,
      Finset.sum_neg_distrib, add_comm]

/-- Signed return derivative of the actual phase, without demanding
regularity of any of the intervening controls. -/
theorem Extremal.return_phase (he : Extremal f T q p u) (hT : 0 < T) (hD : D ⊆ Icc 0 T)
    (ht : t ∈ D) (hacc : AccPt t (𝓟 D)) (ha : q t ∈ (chartAt (E n) a).source) :
    ∃ (v : E k) (ℒ : Filter ℝ), ‖v‖ ≤ 1 ∧ ℒ.NeBot ∧ ℒ ≤ 𝓝[D \ {t}] t ∧
      Tendsto (controlAverage u t) ℒ (𝓝 v) ∧
      HasDerivAtFilter (phase a p) (flowRhs f a v (phase a p t)) (ℒ ×ˢ pure t) := by
  obtain ⟨v,ℒ,hv,hl,hℒ,hm⟩ := he.1.1.average_limit hD ht hacc
  have hℒ' := hℒ.trans (nhdsWithin_mono t (sdiff_subset_sdiff_left hD (t := {t})))
  obtain ⟨s,b,hc,_,hn⟩ := he.1.chartInterval hT (hD ht) ha
  have hx : (phase a p t).1 ∈ (chartAt (E n) a).target := (chartAt (E n) a).map_source ha
  refine ⟨v,ℒ,hv,hl,hℒ,hm,?_⟩
  exact ac_return_direction (V := fun z v => flowRhs f a v z) hT (hD ht) hℒ' he.1.1 hm
    hn (he.2.2.1 _ _ _ hc) (ae_hasDerivAt_of_within (he.phase_derivative hc))
    (fun w => (contDiffAt_phaseFlow f hx w).continuousAt) (flowRhs_affine f hx)

/-- Derivative of the local pairing in a phase direction. -/
theorem pairing_derivative (g : Vec n M) {z : Phase n}
    (hz : z.1 ∈ (chartAt (E n) a).target) (w : Phase n) :
    fderiv ℝ (fun Z : Phase n => Z.2 (localField a g Z.1)) z w =
      z.2 (fderiv ℝ (localField a g) z.1 w.1) + w.2 (localField a g z.1) := by
  have h := ((contDiffAt_localField g hz).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L : Phase n →L[ℝ] ℝ => L w)
    (hasFDerivAt_snd.clm_apply (h.comp z hasFDerivAt_fst)).fderiv

/-- Compatibility at any nonisolated switching zero. The differentiated
equation uses the frozen spatial derivative of the controlled velocity. -/
theorem Extremal.compatible (he : Extremal f T q p u) (hT : 0 < T)
    (ht : t ∈ switchingZeros f T p) (hacc : AccPt t (𝓟 (switchingZeros f T p)))
    (ha : q t ∈ (chartAt (E n) a).source) :
    ∃ v : E k, ‖v‖ ≤ 1 ∧ ∀ i : Fin k,
      let z := phase a p t
      let w := flowRhs f a v z
      z.2 (fderiv ℝ (localField a (f i.succ)) z.1 w.1) +
        w.2 (localField a (f i.succ) z.1) = 0 := by
  have hD : switchingZeros f T p ⊆ Icc 0 T := fun _ h => h.1
  obtain ⟨v,ℒ,hv,hl,hℒ,_,hd⟩ := he.return_phase hT hD ht hacc ha
  refine ⟨v,hv,fun i => ?_⟩
  have hx : (phase a p t).1 ∈ (chartAt (E n) a).target := (chartAt (E n) a).map_source ha
  let G := fun Z : Phase n => Z.2 (localField a (f i.succ) Z.1)
  have hg : ContDiffAt ℝ ∞ G (phase a p t) :=
    contDiffAt_snd.clm_apply ((contDiffAt_localField _ hx).comp _ contDiffAt_fst)
  have hdir := compose_direction (hℒ.trans nhdsWithin_le_nhds) hd
    (hg.differentiableAt (by simp)).hasFDerivAt
  change _ + _ = 0
  rw [← pairing_derivative _ hx]
  apply direction_zero hℒ hdir
  have hq := he.1.2.1 t ht.1
  have hle : ℒ ≤ 𝓝[Icc 0 T] t := hℒ.trans (nhdsWithin_mono t (sdiff_subset.trans hD))
  filter_upwards [hℒ self_mem_nhdsWithin, hle (hq.preimage_mem_nhdsWithin
    ((chartAt (E n) a).open_source.mem_nhds ha))] with r hr har
  change switching f a (phase a p r) i = switching f a (phase a p t) i
  rw [switching_apply f p har, switching_apply f p ha, hr.1.2 i, ht.2 i]

end Fuller
