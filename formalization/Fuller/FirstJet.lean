module

public import Fuller.LocalToGlobal
public import Fuller.Cutoff
public import Fuller.PhaseReturns
public import Fuller.Spanning

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace First

open Whitney

/-- Values and first derivatives of all slots, before imposing any constraint. -/
abbrev Data (n k : ℕ) := (Fin (k+1) → E n) × (Fin (k+1) → E n →L[ℝ] E n)

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}

def read (Z : E n × (Fin (k + 1) → Slot n 1)) : Data n k :=
  (fun i => continuousMultilinearCurryFin0 ℝ (E n) (E n) (Z.2 i 0),
   fun i => continuousMultilinearCurryFin1 ℝ (E n) (E n) (Z.2 i 1))

theorem read_continuous : Continuous (read (n := n) (k := k)) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · exact (continuousMultilinearCurryFin0 ℝ (E n) (E n)).continuous.comp
      ((continuous_apply (0 : Fin 2)).comp ((continuous_apply i).comp continuous_snd))
  · exact (continuousMultilinearCurryFin1 ℝ (E n) (E n)).continuous.comp
      ((continuous_apply (1 : Fin 2)).comp ((continuous_apply i).comp continuous_snd))

def sectionData (f : Fields n k M) (a : M) (y : E n) : Data n k :=
  (fun i => localField a (f i) y, fun i => fderiv ℝ (localField a (f i)) y)

theorem sectionData_smooth (f : Fields n k M) (a : M) :
    ContDiffOn ℝ ∞ (sectionData f a) (chartAt (E n) a).target := by
  refine ContDiffOn.prodMk (contDiffOn_pi.mpr fun i => contDiffOn_localField (f i) a)
    (contDiffOn_pi.mpr fun i y hy => ?_)
  exact ((contDiffAt_localField (f i) hy).fderiv_right (m := ∞) (by simp)).contDiffWithinAt

theorem read_eq (f : Fields n k M) (a x : M) :
    read (chartAt (E n) a x, jets 1 a f x) = sectionData f a (chartAt (E n) a x) := by
  refine Prod.ext rfl ?_
  funext i
  apply ContinuousLinearMap.ext
  intro w
  change continuousMultilinearCurryFin1 ℝ (E n) (E n)
    (iteratedFDeriv ℝ 1 (localField a (f i)) (chartAt (E n) a x)) w = _
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp [sectionData]

/-- An affine polynomial perturbation in the coordinates of the support chart. -/
def polynomial (n k : ℕ) (i : Fin (k + 1)) : Data n k →ₗ[ℝ] E n → E n where
  toFun Z y := Z.1 i + Z.2 i y
  map_add' X Y := by funext y; simp; abel
  map_smul' c X := by funext y; simp [smul_add]

theorem polynomial_smooth (i : Fin (k + 1)) (Z : Data n k) :
    ContDiff ℝ ∞ (polynomial n k i Z) := contDiff_const.add (Z.2 i).contDiff

def translate (F P : Data n k) (y : E n) : Data n k :=
  (fun i => F.1 i + (P.1 i + P.2 i y), F.2 + P.2)

def solve (F Z : Data n k) (y : E n) : Data n k :=
  (fun i => Z.1 i - F.1 i - (Z.2 i - F.2 i) y, Z.2 - F.2)

theorem solve_translate (F P : Data n k) (y : E n) :
    solve F (translate F P y) y = P := by
  simp [solve,translate]

theorem polynomial_jet (B : CoreBox n M) (f : Fields n k M) (P : Data n k)
    {x : M} (hx : x ∈ B.core) :
    let y := chartAt (E n) B.center x
    let L := B.extendTuple (polynomial n k) polynomial_smooth
    sectionData (f + L P) B.center y = translate (sectionData f B.center y) P y := by
  intro y L
  have hy : y ∈ (chartAt (E n) B.center).target := (chartAt (E n) B.center).map_source (B.chart hx)
  have he (i) : localField B.center ((f + L P) i) =ᶠ[𝓝 y]
      localField B.center (f i) + polynomial n k i P := by
    rw [Pi.add_apply, localField_add]
    exact EventuallyEq.rfl.add (B.extendTuple_local _ polynomial_smooth P i hx)
  apply Prod.ext
  · exact funext fun i => (he i).eq_of_nhds
  · funext i
    have h₁ := ((contDiffAt_localField (f i) hy).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (polynomial n k i P) (P.2 i) y :=
      (P.2 i).hasFDerivAt.const_add (P.1 i)
    exact ((h₁.add h₂).congr_of_eventuallyEq (he i)).fderiv

attribute [local instance] whitney

theorem generic_avoidance [T2Space M] [SecondCountableTopology M]
    {U : Set (Data n k)} (ho : IsOpen U)
    (hd : ∀ {D : Set (E n)} {F : E n → Data n k}, ContDiffOn ℝ ∞ F D →
      Dense {P | ∀ y ∈ D, translate (F y) P y ∈ U}) :
    ∃ G : Set (Fields n k M), IsOpen G ∧ Dense G ∧
      ∀ f ∈ G, ∀ x, ∃ a, x ∈ (chartAt (E n) a).source ∧
        sectionData f a (chartAt (E n) a x) ∈ U := by
  cases isEmpty_or_nonempty M with
  | inl _ => exact ⟨univ, isOpen_univ, dense_univ, fun _ _ x => isEmptyElim x⟩
  | inr _ =>
    obtain ⟨C,hl,hc⟩ := CoreBox.cover n M
    have hs (B : CoreBox n M) : CanPerturb B 1 (read ⁻¹' U) := by
      apply step_of_dense_parameters _ (B.extendTuple_vanish (polynomial n k) polynomial_smooth)
      intro f
      refine (hd (sectionData_smooth f B.center)).mono ?_
      intro P hp x hx
      rw [Set.mem_preimage, read_eq, polynomial_jet B f P hx]
      exact hp _ ((chartAt (E n) B.center).map_source (B.chart hx))
    obtain ⟨h₁,h₂⟩ := open_dense_all_cores C hl 1 (fun _ => read ⁻¹' U)
      (fun _ => ho.preimage read_continuous) (fun i => hs (C i))
    refine ⟨_,h₁,h₂,?_⟩
    intro f hf x
    obtain ⟨i, hx⟩ := hc x
    refine ⟨(C i).center,(C i).chart hx,?_⟩
    rw [← read_eq]
    exact hf i x hx

end First
end Fuller
