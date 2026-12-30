module

public import Fuller.Frontier

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open MvPolynomial
open scoped Topology
variable {Y ι I : Type} [Fintype ι]

open MeasureTheory
open scoped ENNReal

theorem large_filter [EMetricSpace Y] {S : Set Y} {m : ℝ≥0∞} (h : m < dimH S) :
    ∃ U : Ultrafilter Y, S ∈ U ∧ ∀ A ∈ U, m < dimH A := by
  let L : Filter Y :=
    { sets := {A | dimH (S \ A) ≤ m}
      univ_sets := by simp
      sets_of_superset := fun ha hab =>
        (dimH_mono (sdiff_subset_sdiff_right hab)).trans ha
      inter_sets := by
        intro A B ha hb
        change dimH (S \ (A ∩ B)) ≤ m
        rw [sdiff_inter,dimH_union]
        exact max_le ha hb }
  have hL : L.NeBot := by
    rw [neBot_iff,ne_eq,← empty_mem_iff_bot]
    change ¬dimH (S \ ∅) ≤ m
    simpa using h.not_ge
  refine ⟨Ultrafilter.of L,Ultrafilter.of_le L (show dimH (S \ S) ≤ m by simp),?_⟩
  intro A ha
  by_contra! hn
  have hb : Aᶜ ∈ L := (dimH_mono (show S \ Aᶜ ⊆ A by simp)).trans hn
  obtain ⟨y,hy,hy'⟩ := Filter.nonempty_of_mem (inter_mem (f := (Ultrafilter.of L : Filter Y)) ha
    (Ultrafilter.of_le L hb))
  exact hy' hy

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Delete the chosen free coordinates. Each of the remaining coordinates
has its own equation with nonzero derivative in that coordinate. -/
theorem diagonal_level [DecidableEq ι] (c : Y ≃L[ℝ] (ι → ℝ)) (s : Finset ι)
    (p : {j // j ∉ s} → MvPolynomial (Option ↥s) ℝ)
    {A : Set Y}
    (h : ∀ x ∈ A, ∀ j : {j // j ∉ s},
      aeval (push (fun i : s => c x i) (c x j)) (p j) = 0 ∧
      aeval (push (fun i : s => c x i) (c x j)) (pderiv none (p j)) ≠ 0) :
    dimH A ≤ (s.card : ℝ≥0∞) := by
  let J := {j // j ∉ s}
  have hc := c.toLinearEquiv.finrank_eq
  rw [finrank_pi] at hc
  have he : finrank ℝ Y - finrank ℝ (J → ℝ) = s.card := by
    rw [hc,finrank_pi,show Fintype.card J = _ from Fintype.card_subtype_compl (· ∈ s),
      Fintype.card_coe]
    have := Finset.card_le_univ s
    omega
  rw [← he]
  apply dimH_le_of_equations
  intro x hx
  let t (j : J) (y : Y) := push (fun i : s => c y i) (c y j)
  let F (y : Y) (j : J) := aeval (t j y) (p j)
  let d (j : J) (i : Option ↥s) : Y →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (i.elim j.val Subtype.val)).comp c.toContinuousLinearMap
  have hd (j : J) : ∃ L : Y →L[ℝ] ℝ, HasStrictFDerivAt (fun y => F y j) L x ∧
      ∀ v, L v = lin (p j) (t j x) (t j v) := by
    have he' (y) : (fun i => d j i y) = t j y := by funext i; cases i <;> rfl
    simpa only [he'] using strict_poly (p j) (d j) x
  choose L hL hl using hd
  refine ⟨F,ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL,?_,?_⟩
  · intro w
    let a (j : J) := aeval (t j x) (pderiv none (p j))
    let v (i : ι) := if hi : i ∉ s then w ⟨i,hi⟩ / a ⟨i,hi⟩ else 0
    refine ⟨c.symm v,?_⟩
    funext j
    change L j (c.symm v) = w j
    rw [hl]
    have hv : t j (c.symm v) = push (0 : ↥s → ℝ) (w j / a j) := by
      unfold t
      rw [c.apply_symm_apply]
      funext i
      cases i with
      | none => exact dite_eq_left j.property
      | some i => exact dite_eq_right (not_not.mpr i.property)
    rw [hv,lin_push]
    simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    exact mul_div_cancel₀ _ (h x hx j).2
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact funext fun j => ((h y hy j).1.trans (h x hx j).1.symm)

/-- The algebraic rank bound is sufficient for the Hausdorff bound on
arbitrary subsets. This uses real implicit functions only at regular levels. -/
theorem AtMost.dimH_le {S : Set Y} {m : ℕ} {c : Y ≃L[ℝ] (ι → ℝ)}
    (h : AtMost c S m) : dimH S ≤ (m : ℝ≥0∞) := by
  classical
  by_contra! hn
  obtain ⟨U,hs,hU⟩ := large_filter hn
  let a := values U c
  obtain ⟨s,he,hi⟩ := select a
  have hb : s.card ≤ m := he.trans_le (h U id hs)
  let J := {j // j ∉ s}
  have hp (j : J) : ∃ p : MvPolynomial (Option ↥s) ℝ,
      aeval (push (fun i : s => a i) (a j)) p = 0 ∧
      aeval (push (fun i : s => a i) (a j)) (pderiv none p) ≠ 0 :=
    relation_last hi (excess_relation a s he.ge (a j) fun _ hz => variation_zero.mp hz j)
  choose p hp₁ hp₂ using hp
  let t (j : J) (x : Y) := push (fun i : s => c x i) (c x j)
  let A := {x | ∀ j : J, aeval (t j x) (p j) = 0 ∧
    aeval (t j x) (pderiv none (p j)) ≠ 0}
  have hA : A ∈ U := by
    refine eventually_all.mpr fun j => ?_
    have ht : values U (t j) = push (fun i : s => a i) (a j) :=
      values_push U (fun x (i : s) => c x i) (fun x => c x j)
    rw [eventually_and,← atU_eq_zero U,← atU_ne_zero U,atU_poly,atU_poly,ht]
    exact ⟨hp₁ j,hp₂ j⟩
  have hd : dimH A ≤ s.card := diagonal_level c s p (fun _ hx => hx)
  exact (hU A hA).not_ge (hd.trans (by exact_mod_cast hb))

end Fuller.Algebraic
