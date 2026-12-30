module

public import Fuller.SwitchSystem
public import Fuller.Visit

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}
variable {a : M} {z : Phase n} {s b t : ℝ}

open Geometry

def chartSystem (f : Fields n k M) (a : M) : SwitchSystem (Phase n) k where
  f := phaseColumn a (f 0)
  B z := linearMix fun i : Fin k => phaseColumn a (f i.succ) z
  h := Fuller.switching f a
  a z := drift (evalLift 1 f a z)
  H z := goh (evalLift 1 f a z)

theorem chartSystem_V (f : Fields n k M) (hz : z.1 ∈ (chartAt (E n) a).target) (v : E k) :
    (chartSystem f a).V z v = flowRhs f a v z := (flowRhs_affine f hz v).symm

theorem column_derivative (f : Fields n k M) (hz : z.1 ∈ (chartAt (E n) a).target)
    (i : Fin k) (j : Fin (k+1)) :
    fderiv ℝ (Fuller.switching f a) z (phaseColumn a (f j) z) i =
      bracket (evalLift 1 f a z) j i.succ := by
  let P : E k →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := fderiv_comp z (P.differentiableAt)
    ((contDiffAt_switching f hz).differentiableAt (by simp))
  rw [P.fderiv] at hd
  change (P.comp (fderiv ℝ (Fuller.switching f a) z)) (phaseColumn a (f j) z) = _
  rw [← hd]
  change fderiv ℝ (fun Z : Phase n => Z.2 (localField a (f i.succ) Z.1)) z _ = _
  rw [pairing_derivative _ hz]
  simp [phaseColumn,bracket,evalLift,value_section,jac_section f hz,sub_eq_add_neg]

theorem chartSystem_rate (f : Fields n k M) (hz : z.1 ∈ (chartAt (E n) a).target) (v : E k) :
    fderiv ℝ (Fuller.switching f a) z ((chartSystem f a).V z v) =
      (chartSystem f a).dh z v := by
  ext i
  change (EuclideanSpace.proj i) (fderiv ℝ (Fuller.switching f a) z
    (phaseColumn a (f 0) z + linearMix (fun j : Fin k => phaseColumn a (f j.succ) z) v)) =
    bracket (evalLift 1 f a z) 0 i.succ - goh (evalLift 1 f a z) v i
  have proj (v : E k) : EuclideanSpace.proj i v = v i := rfl
  simp only [linearMix_apply,map_add,map_sum,map_smul,goh_apply,smul_eq_mul]
  simp only [proj,column_derivative f hz]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [bracket_flip,mul_neg]

theorem phaseColumn_smooth (g : Vec n M) (hz : z.1 ∈ (chartAt (E n) a).target) :
    ContDiffAt ℝ ∞ (phaseColumn a g) z := by
  have h := contDiffAt_localField g hz
  exact (h.comp z contDiffAt_fst).prodMk
    (contDiffAt_snd.clm_comp ((h.fderiv_right (by simp)).comp z contDiffAt_fst)).neg

theorem chartSystem_ready (f : Fields n k M) (hz : z.1 ∈ (chartAt (E n) a).target) :
    (chartSystem f a).Ready z := by
  refine ⟨phaseColumn_smooth _ hz,?_,contDiffAt_switching f hz,
    drift_smooth.contDiffAt.comp z (eval_smooth _ hz _),
    goh_smooth.contDiffAt.comp z (eval_smooth _ hz _),goh_skew _,chartSystem_rate f hz⟩
  change ContDiffAt ℝ ∞ (fun y => ∑ i : Fin k,
    (EuclideanSpace.proj i).smulRight (phaseColumn a (f i.succ) y)) z
  exact ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (phaseColumn_smooth _ hz)

theorem chartSystem_ready_near (f : Fields n k M) (hz : z.1 ∈ (chartAt (E n) a).target) :
    ∀ᶠ y in 𝓝 z, (chartSystem f a).Ready y := by
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((chartAt (E n) a).open_target.mem_nhds hz)] with y hy
  exact chartSystem_ready _ hy

theorem Extremal.arc (he : Extremal f T q p u) (hc : ChartInterval (n := n) T q a s b) :
    (chartSystem f a).Arc (phase a p) u s b := by
  refine ⟨he.2.2.1 a s b hc,?_,?_⟩
  · rw [uIcc_of_le hc.2.1]
    exact fun x hx => chartSystem_ready _ ((chartAt (E n) a).map_source (hc.2.2.2 hx))
  rw [uIcc_of_le hc.2.1]
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_hasDerivAt_of_within (he.phase_derivative hc),
    ae_restrict_of_ae_restrict_of_subset hc.subset he.1.1.2,
    ae_restrict_of_ae_restrict_of_subset hc.subset he.2.2.2] with x hx hdx hu hm
  have hy : (phase a p x).1 ∈ (chartAt (E n) a).target :=
    (chartAt (E n) a).map_source (hc.2.2.2 hx)
  rw [chartSystem_V f hy]
  refine ⟨hdx,hu,fun v hv => ?_⟩
  simpa only [chartSystem,velocity_pair f p (hc.2.2.2 hx),add_le_add_iff_left] using hm.2 v hv

theorem Extremal.return_center (he : Extremal f T q p u) (hT : 0 < T)
    (ht : t ∈ derived (sigmaU T u) 1) (ha : q t ∈ (chartAt (E n) a).source) :
    ∃ w, center (liftedJet 1 f a p t) w := by
  have hh : t ∈ relDerivedSet (switchingZeros f T p) :=
    derived_mono (he.sigmaU_subset_switchingZeros hT) 1 ht
  obtain ⟨v,hv,hv'⟩ := he.compatible hT hh.2 hh.1 ha
  have hz : (phase a p t).1 ∈ (chartAt (E n) a).target := (chartAt (E n) a).map_source ha
  apply center_exists hv
  apply Eq.symm
  apply sub_eq_zero.mp
  change (chartSystem f a).dh (phase a p t) v = 0
  rw [← chartSystem_rate f hz,chartSystem_V f hz]
  ext i
  let P : E k →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := fderiv_comp (phase a p t) P.differentiableAt
    ((contDiffAt_switching f hz).differentiableAt (by simp))
  rw [P.fderiv] at hd
  change (P.comp (fderiv ℝ (Fuller.switching f a) (phase a p t))) _ = 0
  rw [← hd]
  exact (pairing_derivative (f i.succ) hz _).trans (hv' i)

end Fuller
