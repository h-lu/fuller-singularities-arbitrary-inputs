module

public import Fuller.PolynomialJet
public import Fuller.JetVelocity
public import Fuller.LocalToGlobal
public import Fuller.Cutoff
public import Fuller.Dimension

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry

open Whitney
variable {n k r : ℕ}

theorem translate_invertible (x : E n) : (translateCLM (r := r) (k := k) x).IsInvertible := by
  have hb : Function.Bijective (translateLinear (r := r) (k := k) x) :=
    ⟨translate_injective x, LinearMap.injective_iff_surjective.mp (translate_injective x)⟩
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩

/-- Solve for the polynomial parameter producing a prescribed jet. -/
def solveShift (F : E n → Arrays n k r) (Z : Jet n k r) : Arrays n k r :=
  (translateCLM Z.1).inverse (Z.2 - F Z.1)

def shifted (F : E n → Arrays n k r) (A : Arrays n k r) (x : E n) : Jet n k r :=
  (x, F x + translateCLM x A)

theorem solve_shifted (F : E n → Arrays n k r) (A : Arrays n k r) (x : E n) :
    solveShift F (shifted F A x) = A := by
  apply (translate_invertible _).inverse_apply_eq.mpr
  exact add_sub_cancel_left _ _

theorem shifted_solve (F : E n → Arrays n k r) (Z : Jet n k r) :
    shifted F (solveShift F Z) Z.1 = Z := by
  refine Prod.ext rfl ?_
  have h : Z.2 - F Z.1 = translateCLM Z.1 (solveShift F Z) :=
    (translate_invertible Z.1).inverse_apply_eq.mp rfl
  exact (congrArg (F Z.1 + ·) h.symm).trans (add_sub_cancel _ _)

theorem solve_smooth {U : Set (E n)} {F : E n → Arrays n k r} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (solveShift F) {Z | Z.1 ∈ U} := by
  have hi : ContDiff ℝ ∞ (fun x : E n => (translateCLM (r := r) (k := k) x).inverse) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact ((translate_invertible x).contDiffAt_map_inverse).comp x translate_smooth.contDiffAt
  exact (hi.comp contDiff_fst).contDiffOn.clm_apply
    (contDiffOn_snd.sub (hF.comp contDiffOn_fst fun _ h => h))

theorem shifted_smooth {U : Set (E n)} {F : E n → Arrays n k r} (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun Z : Jet n k r => shifted F Z.2 Z.1) {Z | Z.1 ∈ U} :=
  contDiffOn_fst.prodMk ((hF.comp contDiffOn_fst fun _ h => h).add
    ((translate_smooth.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn)

def directions (I : Index n r) := I.2.toMultiset.sort

def degree (I : Index n r) : Fin (r+1) :=
  ⟨(directions I).length, by
    rw [directions, Multiset.length_sort]
    change I.2.val.card < r+1
    rw [I.2.2]
    exact I.1.isLt⟩

def readSlot (Z : Slot n r) (I : Index n r) : E n :=
  Z (degree I) (fun j => axis ((directions I).get j))

def readJet (Z : E n × (Fin (k + 1) → Slot n r)) : Jet n k r :=
  (Z.1,fun i => readSlot (Z.2 i))

theorem readJet_continuous : Continuous (readJet (n := n) (k := k) (r := r)) := by
  refine continuous_fst.prodMk (continuous_pi fun i => continuous_pi fun I => ?_)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (degree I).val => E n) (E n)
    (fun j => axis ((directions I).get j))).continuous.comp
    ((continuous_apply (degree I)).comp ((continuous_apply i).comp continuous_snd))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]

theorem read_section (f : Fields n k M) (a x : M) (r : ℕ) :
    readJet (chartAt (E n) a x, jets r a f x) = sectionJet r f a (chartAt (E n) a x) := rfl

theorem polynomial_section (B : CoreBox n M) (f : Fields n k M) (P : Arrays n k r)
    {x : M} (hx : x ∈ B.core) :
    let y := chartAt (E n) B.center x
    let L := B.extendTuple (polynomial n k r) polynomial_smooth
    sectionJet r (f + L P) B.center y = shifted (fun z => (sectionJet r f B.center z).2) P y := by
  intro y L
  have hy : y ∈ (chartAt (E n) B.center).target := (chartAt (E n) B.center).map_source (B.chart hx)
  refine Prod.ext rfl ?_
  funext i I
  have he : localField B.center ((f + L P) i) =ᶠ[𝓝 y]
      localField B.center (f i) + polynomial n k r i P := by
    rw [Pi.add_apply, localField_add]
    exact EventuallyEq.rfl.add (B.extendTuple_local _ polynomial_smooth P i hx)
  have hh := (he.iteratedFDeriv ℝ (directions I).length).eq_of_nhds
  exact (congrArg (fun D => D (fun j => axis ((directions I).get j))) hh).trans
    (mixed_add (contDiffAt_localField (f i) hy) (polynomial_smooth i P).contDiffAt I)

end Geometry
end Fuller
