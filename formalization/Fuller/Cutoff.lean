module

public import Fuller.WhitneyJet

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace CoreBox

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] (B : CoreBox n M)

def raw (g : E n → E n) (x : M) : TangentSpace 𝓘(ℝ, E n) x :=
  (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) B.center).symmL ℝ x
    (g (chartAt (E n) B.center x))

theorem components_raw {x : M} (hx : x ∈ (chartAt (E n) B.center).source)
    (g : E n → E n) : components B.center x (B.raw g x) = g (chartAt (E n) B.center x) :=
  Trivialization.continuousLinearMapAt_symmL _ hx _

theorem raw_smooth (g : E n → E n) (hg : ContDiff ℝ ∞ g) :
    ContMDiffOn 𝓘(ℝ, E n) (𝓘(ℝ, E n).prod 𝓘(ℝ, E n)) ∞
      (fun x => TotalSpace.mk' (E n) x (B.raw g x)) (chartAt (E n) B.center).source := by
  let e := trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) B.center
  apply (e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E n)) (n := ∞) (s := B.raw g)).mpr
  apply (hg.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := B.center)
    (I := 𝓘(ℝ, E n)))).congr
  intro x hx
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hx _).symm.trans (B.components_raw hx g)

/-- Multiply the local section by the cutoff before using it globally. -/
def extend (g : E n → E n) (hg : ContDiff ℝ ∞ g) : Vec n M :=
  ⟨B.cutoff • B.raw g, B.smooth.contMDiffOn.smul_section_of_tsupport
    (chartAt (E n) B.center).open_source B.inside (B.raw_smooth g hg)⟩

theorem extend_vanish {x : M} (hx : x ∉ tsupport B.cutoff) (g : E n → E n)
    (hg : ContDiff ℝ ∞ g) : B.extend g hg x = 0 := by
  simp [extend, image_eq_zero_of_notMem_tsupport hx]

theorem extend_local (g : E n → E n) (hg : ContDiff ℝ ∞ g) {x : M} (hx : x ∈ B.core) :
    localField B.center (B.extend g hg) =ᶠ[𝓝 (chartAt (E n) B.center x)] g := by
  let e := chartAt (E n) B.center
  have hy := e.map_source (B.chart hx)
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv (B.chart hx)] using (e.continuousAt_symm hy).tendsto
  filter_upwards [ht.eventually (B.plateau x hx), e.open_target.mem_nhds hy] with y h hy'
  change components B.center (e.symm y) (B.cutoff (e.symm y) • B.raw g (e.symm y)) = _
  rw [show B.cutoff (e.symm y) = 1 from h, one_smul, B.components_raw (e.map_target hy')]
  exact congrArg g (e.right_inv hy')

variable {P : Type*} [AddCommGroup P] [Module ℝ P]

def extendLinear (L : P →ₗ[ℝ] (E n → E n)) (hL : ∀ p, ContDiff ℝ ∞ (L p)) :
    P →ₗ[ℝ] Vec n M where
  toFun p := B.extend (L p) (hL p)
  map_add' p q := by
    ext x
    simp [extend, raw, smul_add]
  map_smul' c p := by
    ext x
    simp [extend, raw, smul_comm (B.cutoff x) c]

def extendTuple (L : Fin (k + 1) → P →ₗ[ℝ] (E n → E n))
    (hL : ∀ i p, ContDiff ℝ ∞ (L i p)) : P →ₗ[ℝ] Fields n k M :=
  LinearMap.pi fun i => B.extendLinear (L i) (hL i)

theorem extendTuple_vanish (L : Fin (k + 1) → P →ₗ[ℝ] (E n → E n))
    (hL : ∀ i p, ContDiff ℝ ∞ (L i p)) (p : P) (i) (x) (hx : x ∉ tsupport B.cutoff) :
    B.extendTuple L hL p i x = 0 := B.extend_vanish hx _ (hL i p)

theorem extendTuple_local (L : Fin (k + 1) → P →ₗ[ℝ] (E n → E n))
    (hL : ∀ i p, ContDiff ℝ ∞ (L i p)) (p : P) (i) {x : M} (hx : x ∈ B.core) :
    localField B.center (B.extendTuple L hL p i) =ᶠ[𝓝 (chartAt (E n) B.center x)] L i p :=
  B.extend_local _ (hL i p) hx

end CoreBox

end Fuller
