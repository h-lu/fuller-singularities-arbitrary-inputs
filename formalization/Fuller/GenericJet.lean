module

public import Fuller.JetPerturbation

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry

open Whitney Module
variable {n k r : ℕ}

def evaluation (F : E n → Arrays n k r) (X : Jet n k r) := shifted F X.2 X.1

theorem evaluation_submersive {U : Set (E n)} (ho : IsOpen U) {F : E n → Arrays n k r}
    (hF : ContDiffOn ℝ ∞ F U) {X : Jet n k r} (hX : X.1 ∈ U) :
    Function.Surjective (fderiv ℝ (evaluation F) X) := by
  let R := fun Z : Jet n k r => (Z.1, solveShift F Z)
  have hR : ContDiffOn ℝ ∞ R {Z | Z.1 ∈ U} := contDiffOn_fst.prodMk (solve_smooth hF)
  have hp : IsOpen {Z : Jet n k r | Z.1 ∈ U} := ho.preimage continuous_fst
  let Y := evaluation F X
  have hY : Y.1 ∈ U := hX
  have h₁ : R Y = X := Prod.ext rfl (solve_shifted F X.2 X.1)
  have h₂ : evaluation F ∘ R = id := funext (shifted_solve F)
  have hd := ((hR.contDiffAt (hp.mem_nhds (show Y ∈ _ from hY))).differentiableAt
    (by simp)).hasFDerivAt
  have he : DifferentiableAt ℝ (evaluation F) (R Y) := by
    rw [h₁]
    exact ((shifted_smooth hF).contDiffAt (hp.mem_nhds hX)).differentiableAt (by simp)
  have hh := (he.hasFDerivAt.comp Y hd).fderiv
  rw [h₂, h₁, fderiv_id] at hh
  exact fun z => ⟨fderiv ℝ R Y z, (congrArg (fun L : Jet n k r →L[ℝ] Jet n k r => L z) hh).symm⟩

/-- The parameterized evaluation is transverse to every stratum described
by the reviewed regular local equations. -/
theorem evaluation_transverse {U : Set (E n)} (ho : IsOpen U) {F : E n → Arrays n k r}
    (hF : ContDiffOn ℝ ∞ F U) {S : Set (Jet n k r)} {c : ℕ}
    (hS : ∀ y ∈ S, ∃ g : Jet n k r → E c, patch S y g) :
    transverse {X | X.1 ∈ U} (evaluation F) S c := by
  have hp : IsOpen {X : Jet n k r | X.1 ∈ U} := ho.preimage continuous_fst
  refine ⟨hp, shifted_smooth hF, ?_⟩
  intro X hX hs
  obtain ⟨g,hg⟩ := hS (evaluation F X) hs
  refine ⟨g,hg,?_⟩
  obtain ⟨V,hV,hv,hd,_,hsg⟩ := hg
  have h₁ := (hd.contDiffAt (hV.mem_nhds hv)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (evaluation F) X :=
    ((shifted_smooth hF).contDiffAt (hp.mem_nhds hX)).differentiableAt (by simp)
  rw [fderiv_comp X h₁ h₂]
  exact hsg.comp (evaluation_submersive ho hF hX)

/-- Inverting the evaluation in its parameter gives a direct proof of
the dimension estimate on bad parameters, including countable unions. -/
theorem dense_avoid_shifts {Z : Set (Jet n k r)}
    (hd : dimH Z < finrank ℝ (Arrays n k r))
    {U : Set (E n)} {F : E n → Arrays n k r} (hF : ContDiffOn ℝ ∞ F U) :
    Dense {A | ∀ x ∈ U, shifted F A x ∉ Z} := by
  have h := ((solve_smooth hF).differentiableOn (by simp)).mono
    (show Z ∩ {Y | Y.1 ∈ U} ⊆ _ from inter_subset_right)
  refine (h.dense_compl_image_of_dimH_lt_finrank
    ((dimH_mono inter_subset_left).trans_lt hd)).mono ?_
  intro A hA x hx hz
  exact hA ⟨shifted F A x, ⟨hz,hx⟩, solve_shifted F A x⟩

attribute [local instance] whitney
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- Avoid a closed low-dimensional incidence projection in at least one
valid chart at every point. This uses a common finite order on all cores. -/
theorem generic_avoidance {Z : Set (Jet n k r)}
    (hc : IsClosed Z) (hd : dimH Z < finrank ℝ (Arrays n k r)) :
    ∃ G : Set (Fields n k M), IsOpen G ∧ Dense G ∧
      ∀ f ∈ G, ∀ x, ∃ a, x ∈ (chartAt (E n) a).source ∧
        sectionJet r f a (chartAt (E n) a x) ∉ Z := by
  cases isEmpty_or_nonempty M with
  | inl _ => exact ⟨univ,isOpen_univ,dense_univ,fun _ _ x => isEmptyElim x⟩
  | inr _ =>
    obtain ⟨C,hl,hcov⟩ := CoreBox.cover n M
    have hs (B : CoreBox n M) : CanPerturb B r (readJet ⁻¹' Zᶜ) := by
      apply step_of_dense_parameters _ (B.extendTuple_vanish (polynomial n k r) polynomial_smooth)
      intro f
      refine (dense_avoid_shifts hd (section_smooth f B.center r).snd).mono ?_
      intro P hp x hx
      rw [Set.mem_preimage, read_section, polynomial_section B f P hx]
      exact hp _ ((chartAt (E n) B.center).map_source (B.chart hx))
    obtain ⟨h₁,h₂⟩ := open_dense_all_cores C hl r (fun _ => readJet ⁻¹' Zᶜ)
      (fun _ => hc.isOpen_compl.preimage readJet_continuous) (fun i => hs (C i))
    refine ⟨_,h₁,h₂,?_⟩
    intro f hf x
    obtain ⟨i, hx⟩ := hcov x
    exact ⟨(C i).center,(C i).chart hx,hf i x hx⟩

end Geometry
end Fuller
