module

public import Fuller.Geometry
public import Fuller.PhaseReturns
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry

variable {n r : ℕ}

def axis (i : Fin n) : E n := EuclideanSpace.single i 1

/-- Repeated real directional derivatives, in the displayed order. -/
def diffList (g : E n → E n) : List (Fin n) → E n → E n
  | [] => g
  | i :: l => fun z => fderiv ℝ (diffList g l) z (axis i)

variable {g : E n → E n} {U : Set (E n)} {y : E n}

theorem diffList_smooth (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (l : List (Fin n)) :
    ContDiffOn ℝ ∞ (diffList g l) U := by
  induction l with
  | nil => exact hg
  | cons i l ih =>
    intro z hz
    have h := ih.contDiffAt (ho.mem_nhds hz)
    exact ((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

theorem diffList_two (hg : ContDiffAt ℝ ∞ g y) (i j : Fin n) :
    fderiv ℝ (fun z => fderiv ℝ g z (axis j)) y (axis i) =
      fderiv ℝ (fderiv ℝ g) y (axis i) (axis j) := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const (axis j))]
  simp

/-- Symmetry for C∞ fields, proved from second derivative symmetry, without
an analyticity hypothesis. -/
theorem diffList_perm (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    {l m : List (Fin n)} (h : l.Perm m) : EqOn (diffList g l) (diffList g m) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons i h ih =>
    intro y hy
    have he := ih.eventuallyEq_of_mem (ho.mem_nhds hy)
    simp only [diffList, he.fderiv_eq]
  | swap i j l =>
    intro y hy
    have hs := (diffList_smooth ho hg l).contDiffAt (ho.mem_nhds hy)
    simp only [diffList, diffList_two hs]
    exact hs.isSymmSndFDerivAt (by simp) _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem diffList_eq_iterated (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (l : List (Fin n)) :
    EqOn (diffList g l)
      (fun z => iteratedFDeriv ℝ l.length g z (fun j => axis (l.get j))) U := by
  induction l with
  | nil => intro z _; rfl
  | cons i l ih =>
    intro z hz
    have he := ih.eventuallyEq_of_mem (ho.mem_nhds hz)
    have hd := ((hg.contDiffAt (ho.mem_nhds hz)).iteratedFDeriv_right
      (m := ∞) (i := l.length) (by simp)).differentiableAt (by simp)
    simp only [diffList, he.fderiv_eq]
    exact (hd.iteratedFDeriv_succ_apply_left'
      (m := fun j => axis ((i :: l).get j))).symm

theorem mixed_eq_list (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (I : Index n r) (l : List (Fin n)) (hl : (l : Multiset (Fin n)) = I.2.toMultiset) :
    EqOn (fun z => mixed g z I) (diffList g l) U := by
  let a := I.2.toMultiset.sort
  have hperm : a.Perm l := Multiset.coe_eq_coe.mp ((Multiset.sort_eq _ _).trans hl.symm)
  exact (diffList_eq_iterated ho hg a).symm.trans (diffList_perm ho hg hperm)

theorem mixed_smooth (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (I : Index n r) :
    ContDiffOn ℝ ∞ (fun z => mixed g z I) U :=
  (diffList_smooth ho hg I.2.toMultiset.sort).congr
    (mixed_eq_list ho hg I _ (Multiset.sort_eq _ _))

theorem mixed_empty (g : E n → E n) (y : E n) : mixed g y (emptyIdx (r := r)) = g y := by
  have h : (emptyIdx (n := n) (r := r)).2.toMultiset.sort = [] := by simp [emptyIdx]
  exact congrArg (fun l : List (Fin n) => iteratedFDeriv ℝ l.length g y (fun j => axis (l.get j))) h

theorem mixed_axis (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hy : y ∈ U)
    (I : Index n r) (i : Fin n) :
    fderiv ℝ (fun z => mixed g z I) y (axis i) = mixed g y (extra i I) := by
  let l := I.2.toMultiset.sort
  have he := (mixed_eq_list ho hg I l (Multiset.sort_eq _ _)).eventuallyEq_of_mem (ho.mem_nhds hy)
  have hl : ((i :: l) : Multiset (Fin n)) = (extra i I).2.toMultiset := by
    change i ::ₘ (↑l : Multiset _) = i ::ₘ I.2.toMultiset
    rw [show (l : Multiset (Fin n)) = I.2.toMultiset from Multiset.sort_eq _ _]
  rw [he.fderiv_eq]
  exact (mixed_eq_list ho hg (extra i I) (i :: l) hl hy).symm

theorem sum_axis (z : E n) : ∑ i, z i • axis i = z := by
  simpa [axis] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z

theorem mixed_fderiv (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hy : y ∈ U)
    (I : Index n r) (v : E n) :
    fderiv ℝ (fun z => mixed g z I) y v = ∑ i, v i • mixed g y (extra i I) := by
  conv_lhs => arg 2; rw [← sum_axis v]
  simp only [map_sum, map_smul, mixed_axis ho hg hy]

end Geometry
end Fuller
