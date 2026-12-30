module

public import Fuller.FirstCompatibility

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

open Module
open scoped ENNReal

namespace First
variable {n k : ℕ}

theorem diff_solve : Differentiable ℝ (fun x : Data n k × Data n k × E n =>
    solve x.1 x.2.1 x.2.2) := by
  unfold solve
  fun_prop

theorem dense_regular (hn : 1 ≤ n) (hk : 2*n ≤ k+1) {D : Set (E n)}
    {F : E n → Data n k} (hF : ContDiffOn ℝ ∞ F D) :
    Dense {P | ∀ y ∈ D, translate (F y) P y ∈ regular n k} := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let S : Set (Base n k) := {x | x.1.1 ∈ D} ∩ ⋃ j, baseIncidence k (b j)
  let R : Set (Moving n k) := {x | x.1.1.1 ∈ D} ∩ ⋃ j, movingIncidence k (b j)
  let G := fun x : Base n k => solve (F x.1.1) x.2 x.1.1
  let H := fun x : Moving n k => G x.1
  have hf := hF.differentiableOn (by simp)
  have hdG : DifferentiableOn ℝ G S :=
    diff_solve.comp_differentiableOn ((hf.comp differentiableOn_fst.fst (show MapsTo (fun x => x.1.1) S D from fun _ hx => hx.1)).prodMk
      (differentiableOn_snd.prodMk differentiableOn_fst.fst))
  have hdH : DifferentiableOn ℝ H R :=
    diff_solve.comp_differentiableOn ((hf.comp differentiableOn_fst.fst.fst (show MapsTo (fun x => x.1.1.1) R D from fun _ hx => hx.1)).prodMk
      (differentiableOn_fst.snd.prodMk differentiableOn_fst.fst.fst))
  let m := finrank ℝ (Data n k)
  have hm : 0 < m := rank_data_pos hn k
  have hs : dimH S ≤ ((m-1 : ℕ) : ℝ≥0∞) := by
    refine (dimH_mono (show S ⊆ ⋃ j, baseIncidence k (b j) from inter_subset_right)).trans ?_
    rw [dimH_iUnion]
    exact iSup_le fun j => (dim_base (k := k) (b j)).trans (Nat.cast_le.mpr (by dsimp [m]; omega))
  have hr : dimH R ≤ ((m-1 : ℕ) : ℝ≥0∞) := by
    refine (dimH_mono (show R ⊆ ⋃ j, movingIncidence k (b j) from inter_subset_right)).trans ?_
    rw [dimH_iUnion]
    exact iSup_le fun j => (dim_moving (k := k) (b j)).trans (Nat.cast_le.mpr (by dsimp [m]; omega))
  have hbad : dimH ((G '' S) ∪ (H '' R)) < m := by
    rw [dimH_union]
    exact (max_le (hdG.dimH_image_le.trans hs) (hdH.dimH_image_le.trans hr)).trans_lt
      (Nat.cast_lt.mpr (by omega))
  refine (dense_compl_of_dimH_lt_finrank hbad).mono ?_
  intro P hP y hy p hp v _ hv
  have hne : p ≠ 0 := norm_ne_zero_iff.mp (hp ▸ one_ne_zero)
  obtain ⟨j,hj⟩ := Spanning.basis_nonzero hne
  apply hP
  rcases normalize_compatibility hv hj y with ⟨r,hr⟩|⟨r,w,d,hr⟩
  · exact Or.inl ⟨((y,r), translate (F y) P y), ⟨hy, mem_iUnion.mpr ⟨j,hr⟩⟩, solve_translate _ _ _⟩
  · exact Or.inr ⟨(((y,r), translate (F y) P y),w,d), ⟨hy, mem_iUnion.mpr ⟨j,hr⟩⟩,
      solve_translate _ _ _⟩

end First

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k}

/-- Direct contradiction to first-order avoidance at any accumulating zero. -/
theorem Extremal.not_regular (he : Extremal f T q p u) (hT : 0 < T)
    {t : ℝ} (ht : t ∈ switchingZeros f T p) (hacc : AccPt t (𝓟 (switchingZeros f T p)))
    {a : M} (ha : q t ∈ (chartAt (E n) a).source) :
    First.sectionData f a (chartAt (E n) a (q t)) ∉ First.regular n k := by
  intro hreg
  obtain ⟨v,hv,h⟩ := he.compatible hT ht hacc ha
  apply First.compatibility_excluded hreg (localCostate_ne ha (he.2.1 t ht.1)) hv
  constructor
  · intro i
    exact (switching_apply f p ha i).trans (ht.2 i)
  · intro i
    have hi := h i
    have hx := (chartAt (E n) a).map_source ha
    simp only [phase, flowRhs, fderiv_localVelocity f v hx] at hi
    rw [add_comm]
    exact hi

end Fuller
