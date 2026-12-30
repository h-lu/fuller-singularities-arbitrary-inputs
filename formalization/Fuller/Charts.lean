module

public import Fuller.Model
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}

abbrev Phase (d : ℕ) := E d × (E d →L[ℝ] ℝ)

def phase (a : M) {q : ℝ → M} (p : Costate n q) (t : ℝ) : Phase n :=
  (chartAt (E n) a (q t), localCostate a p t)

def switching (f : Fields n k M) (a : M) (z : Phase n) : E k :=
  WithLp.toLp 2 fun i => z.2 (localField a (f i.succ) z.1)

/-- The local phase velocity, differentiating at a fixed control value. -/
def flowRhs (f : Fields n k M) (a : M) (v : E k) (z : Phase n) : Phase n :=
  (localVelocity f a v z.1, -z.2.comp (fderiv ℝ (localVelocity f a v) z.1))

theorem localField_chart {a x : M} (g : Vec n M) (hx : x ∈ (chartAt (E n) a).source) :
    localField a g (chartAt (E n) a x) = components a x (g x) := by
  exact congrArg (fun y => components a y (g y)) ((chartAt (E n) a).left_inv hx)

theorem localCostate_components {a : M} {t : ℝ} (p : Costate n q)
    (ht : q t ∈ (chartAt (E n) a).source) (w : TangentSpace 𝓘(ℝ, E n) (q t)) :
    localCostate a p t (components a (q t) w) = p t w := by
  unfold localCostate components
  rw [ContinuousLinearMap.comp_apply, Trivialization.symmL_continuousLinearMapAt _ ht]

theorem localCostate_ne {a : M} {t : ℝ} (ht : q t ∈ (chartAt (E n) a).source)
    (hn : p t ≠ 0) : localCostate a p t ≠ 0 := by
  intro he
  apply hn
  ext w
  rw [← localCostate_components p ht, he]
  rfl

theorem switching_apply (f : Fields n k M) {a : M} {t : ℝ} (p : Costate n q)
    (ht : q t ∈ (chartAt (E n) a).source) (i : Fin k) :
    switching f a (phase a p t) i = p t (f i.succ (q t)) := by
  change localCostate a p t (localField a (f i.succ) (chartAt (E n) a (q t))) = _
  rw [localField_chart _ ht, localCostate_components p ht]

theorem contMDiffOn_components (g : Vec n M) (a : M) :
    ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ (fun x => components a x (g x))
      (chartAt (E n) a).source := by
  let e := trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) a
  have H := (e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E n)) (n := ∞) (s := g)).mp
    g.contMDiff.contMDiffOn
  exact H.congr fun x hx => e.continuousLinearMapAt_apply_of_mem ℝ hx _

theorem contDiffOn_localField (g : Vec n M) (a : M) :
    ContDiffOn ℝ ∞ (localField a g) (chartAt (E n) a).target :=
  contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_components g a).comp
    contMDiffOn_chart_symm (chartAt (E n) a).mapsTo_symm

theorem contDiffAt_localField (g : Vec n M) {a : M} {y : E n}
    (hy : y ∈ (chartAt (E n) a).target) : ContDiffAt ℝ ∞ (localField a g) y :=
  (contDiffOn_localField g a).contDiffAt ((chartAt (E n) a).open_target.mem_nhds hy)

theorem contDiffAt_switching (f : Fields n k M) {a : M} {z : Phase n}
    (hz : z.1 ∈ (chartAt (E n) a).target) : ContDiffAt ℝ ∞ (switching f a) z := by
  rw [contDiffAt_piLp]
  intro i
  exact contDiffAt_snd.clm_apply ((contDiffAt_localField (f i.succ) hz).comp z contDiffAt_fst)

theorem contDiffAt_velocity (f : Fields n k M) {a : M}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : X → E k} {y : X → E n} {x : X}
    (hv : ContDiffAt ℝ ∞ v x) (hy : ContDiffAt ℝ ∞ y x)
    (hx : y x ∈ (chartAt (E n) a).target) :
    ContDiffAt ℝ ∞ (fun w => localVelocity f a (v w) (y w)) x := by
  refine ((contDiffAt_localField (f 0) hx).comp x hy).add ?_
  exact ContDiffAt.sum fun i _ =>
    (((contDiffAt_piLp 2).mp hv) i).smul ((contDiffAt_localField (f i.succ) hx).comp x hy)

theorem contDiffAt_flowRhs (f : Fields n k M) {a : M} {z : Phase n} {v : Phase n → E k}
    (hv : ContDiffAt ℝ ∞ v z) (hz : z.1 ∈ (chartAt (E n) a).target) :
    ContDiffAt ℝ ∞ (fun w => flowRhs f a (v w) w) z := by
  refine (contDiffAt_velocity f hv contDiffAt_fst hz).prodMk ?_
  apply ContDiffAt.neg
  apply contDiffAt_snd.clm_comp
  refine ContDiffAt.fderiv (n := ∞) (f := fun w y => localVelocity f a (v w) y) ?_ contDiffAt_fst (by simp)
  exact contDiffAt_velocity f (hv.comp (z, z.1) contDiffAt_fst) contDiffAt_snd hz

end Fuller
