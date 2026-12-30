module

public import Fuller.Mixed
public import Fuller.Frame

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}
variable {r : ℕ} {a : M} {y : E n} {z : Phase n} {t : ℝ}

def evalLift (r : ℕ) (f : Fields n k M) (a : M) (z : Phase n) : Lift n k r :=
  (sectionJet r f a z.1,z.2)

theorem truncate_eval (f : Fields n k M) (a : M) (z : Phase n) :
    truncate (evalLift (r+1) f a z) = evalLift r f a z := rfl

theorem truncate_actual (f : Fields n k M) (a : M) (p : Costate n q) (t : ℝ) :
    truncate (liftedJet (r+1) f a p t) = liftedJet r f a p t := rfl

theorem value_section (f : Fields n k M) (a : M) (y : E n) (i : Fin (k+1)) :
    value (sectionJet r f a y).2 i = localField a (f i) y := mixed_empty _ _

theorem jac_section (f : Fields n k M) (hy : y ∈ (chartAt (E n) a).target) (i : Fin (k+1)) :
    jac (sectionJet (r+1) f a y).2 i = fderiv ℝ (localField a (f i)) y := by
  apply ContinuousLinearMap.ext
  intro v
  have hh := mixed_fderiv (chartAt (E n) a).open_target (contDiffOn_localField (f i) a) hy
    (emptyIdx (r := r)) v
  simp only [mixed_empty] at hh
  rw [jac, sum_apply]
  exact hh.symm

theorem baseVelocity_section (f : Fields n k M) (a : M) (y : E n) (v : E k) :
    baseVelocity (sectionJet r f a y).2 v = localVelocity f a v y := by
  simp only [baseVelocity, value_section, localVelocity]

theorem jacVelocity_section (f : Fields n k M) (hy : y ∈ (chartAt (E n) a).target) (v : E k) :
    jacVelocity (sectionJet (r+1) f a y).2 v = fderiv ℝ (localVelocity f a v) y := by
  simp only [jacVelocity, jac_section f hy, fderiv_localVelocity f v hy]

theorem section_smooth (f : Fields n k M) (a : M) (r : ℕ) :
    ContDiffOn ℝ ∞ (sectionJet r f a) (chartAt (E n) a).target :=
  contDiffOn_id.prodMk (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun I =>
    mixed_smooth (chartAt (E n) a).open_target (contDiffOn_localField (f i) a) I)

theorem eval_smooth (f : Fields n k M) (hz : z.1 ∈ (chartAt (E n) a).target) (r : ℕ) :
    ContDiffAt ℝ ∞ (evalLift r f a) z :=
  (((section_smooth f a r).contDiffAt ((chartAt (E n) a).open_target.mem_nhds hz)).comp z
    contDiffAt_fst).prodMk contDiffAt_snd

theorem section_deriv (f : Fields n k M) (hy : y ∈ (chartAt (E n) a).target)
    (v : E n) (r : ℕ) :
    fderiv ℝ (sectionJet r f a) y v =
      (v, fun i I => ∑ l : Fin n, v l • (sectionJet (r+1) f a y).2 i (extra l I)) := by
  let G := fun i (I : Index n r) (w : E n) => mixed (localField a (f i)) w I
  let L := ContinuousLinearMap.pi fun i : Fin (k+1) =>
    ContinuousLinearMap.pi fun I => fderiv ℝ (G i I) y
  have hd : HasFDerivAt (sectionJet r f a) ((ContinuousLinearMap.id ℝ (E n)).prod L) y := by
    refine (hasFDerivAt_id _).prodMk (hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun I => ?_)
    exact (((mixed_smooth (chartAt (E n) a).open_target (contDiffOn_localField (f i) a) I).contDiffAt
      ((chartAt (E n) a).open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  rw [hd.fderiv]
  refine Prod.ext rfl ?_
  exact funext fun i => funext fun I => mixed_fderiv (chartAt (E n) a).open_target
    (contDiffOn_localField (f i) a) hy I v

/-- The actual derivative of the jet evaluation and dual lift. -/
theorem total_eq (f : Fields n k M) (hz : z.1 ∈ (chartAt (E n) a).target) (v : E k) (r : ℕ) :
    fderiv ℝ (evalLift r f a) z (flowRhs f a v z) = total (evalLift (r+1) f a z) v := by
  have h := (((section_smooth f a r).contDiffAt
    ((chartAt (E n) a).open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have he := ((h.comp z hasFDerivAt_fst).prodMk hasFDerivAt_snd).fderiv
  change fderiv ℝ (fun w : Phase n => ((sectionJet r f a ∘ Prod.fst) w,w.2)) z _ = _
  rw [he]
  apply Prod.ext
  · change fderiv ℝ (sectionJet r f a) z.1 (localVelocity f a v z.1) = _
    simp only [section_deriv f hz, total, evalLift, baseVelocity_section]
  · change -(z.2.comp (fderiv ℝ (localVelocity f a v) z.1)) =
      -(z.2.comp (jacVelocity (sectionJet (r+1) f a z.1).2 v))
    rw [jacVelocity_section f hz]

theorem switching_actual (f : Fields n k M) (p : Costate n q)
    (ha : q t ∈ (chartAt (E n) a).source) (r : ℕ) (i : Fin k) :
    switching (liftedJet r f a p t) i = p t (f i.succ (q t)) := by
  change localCostate a p t (value (sectionJet r f a (chartAt (E n) a (q t))).2 i.succ) = _
  rw [value_section]
  exact switching_apply f p ha i

theorem allowed_actual (frames : Bool) (hf : frames = true →
    ∀ x : M, LinearIndependent ℝ (fun i => f i x)) (he : Extremal f T q p u)
    (ht : t ∈ Icc 0 T) (ha : q t ∈ (chartAt (E n) a).source) (r : ℕ) :
    allowed frames (liftedJet r f a p t) := by
  refine ⟨localCostate_ne ha (he.2.1 t ht), fun h => ?_⟩
  have hh := (Whitney.independent_coords f ha).mpr (hf h _)
  change LinearIndependent ℝ (value (sectionJet r f a (chartAt (E n) a (q t))).2)
  rw [show value (sectionJet r f a (chartAt (E n) a (q t))).2 =
    Whitney.values (chartAt (E n) a (q t),Whitney.jets 0 a f (q t)) from
    funext fun i => value_section f a _ i]
  exact hh

end Geometry
end Fuller
