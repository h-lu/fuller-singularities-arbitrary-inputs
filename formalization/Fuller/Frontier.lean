module

public import Fuller.PolynomialLevel

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open MvPolynomial
open scoped Topology
variable {Y ι I : Type} [Fintype ι]

section
variable [TopologicalSpace Y]

/-- Refine a family at points in the closure of A by points of A, preserving
every eventually satisfied open condition, even an infinite family of them. -/
theorem approach (U : Ultrafilter I) (x : I → Y) (A : Set Y)
    (h : ∀ᶠ i in (U : Filter I), x i ∈ closure A) :
    ∃ V : Ultrafilter Y, A ∈ V ∧
      ∀ O : Set Y, IsOpen O → (∀ᶠ i in (U : Filter I), x i ∈ O) → O ∈ V := by
  let B := (U : Filter I).bind (fun i => 𝓝[A] (x i))
  have hB : NeBot B := by
    rw [neBot_iff,ne_eq,← empty_mem_iff_bot]
    intro he
    obtain ⟨i,hi,hi'⟩ := (h.and (mem_bind'.mp he)).exists
    exact (mem_closure_iff_nhdsWithin_neBot.mp hi).ne (empty_mem_iff_bot.mp hi')
  refine ⟨Ultrafilter.of B, Ultrafilter.of_le B ?_, fun O ho hx => Ultrafilter.of_le B ?_⟩
  · exact mem_bind'.mpr (Eventually.of_forall fun _ => self_mem_nhdsWithin)
  · exact mem_bind'.mpr (hx.mono fun _ hi => mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hi))

omit [Fintype ι] in
theorem poly_continuous (p : MvPolynomial ι ℝ) (c : Y → ι → ℝ)
    (hc : ∀ j, Continuous (fun y => c y j)) : Continuous (fun y => aeval (c y) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul,aeval_X]; exact hp.mul (hc j)

variable {c : Y → ι → ℝ} {S : Set Y} {m : ℕ}

/-- At maximal rank a germ relation vanishes locally on the original real set.
Otherwise nearby points where it is nonzero would give one more algebraically
independent coordinate. -/
theorem AtMost.local_zero (h : AtMost c S m) (hc : ∀ j, Continuous (fun y => c y j))
    (U : Ultrafilter I) (x : I → Y)
    (hr : m ≤ rk (variation (values U (fun i => c (x i)))))
    (p : MvPolynomial ι ℝ) (hp : aeval (values U (fun i => c (x i))) p = 0) :
    ∀ᶠ i in (U : Filter I), ∀ᶠ y in 𝓝 (x i), y ∈ S → aeval (c y) p = 0 := by
  by_contra he
  let A := {y | y ∈ S ∧ aeval (c y) p ≠ 0}
  have hf : ∀ᶠ i in (U : Filter I), x i ∈ closure A := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with i hi
    rw [mem_closure_iff_frequently]
    exact fun hn => hi (hn.mono fun y hy hy' => by_contra fun hne => hy ⟨hy',hne⟩)
  obtain ⟨V,hA,hV⟩ := approach U x A hf
  change ∀ᶠ y in (V : Filter Y), y ∈ S ∧ aeval (c y) p ≠ 0 at hA
  obtain ⟨s,hs,hi⟩ := select (values U (fun i => c (x i)))
  have hb : rk (variation (values V c)) ≤ s.card :=
    (h V id (hA.mono fun _ hy => hy.1)).trans (hr.trans_eq hs.symm)
  have hn : aeval (values V c) p ≠ 0 := by
    rw [← atU_poly,atU_ne_zero]
    exact hA.mono fun _ hy => hy.2
  have hd := excess_relation (values V c) s hb (aeval (values V c) p) (by
    intro D hD
    rw [derivation_eval,show (fun j => D (values V c j)) = 0 from hD,map_zero])
  obtain ⟨q,hq,hq'⟩ := relation_off_zero hn hd
  let d (y : Y) := push (fun i : s => c y i) (aeval (c y) p)
  have hd' : ∀ j, Continuous (fun y => d y j) := by
    rintro (_|i)
    · exact poly_continuous p c hc
    · exact hc i
  have ht {J : Type} (W : Ultrafilter J) (z : J → Y) :
      atU W (fun j => aeval (d (z j)) q) =
        aeval (push (fun i : s => values W (fun j => c (z j)) i)
          (aeval (values W (fun j => c (z j))) p)) q := by
    unfold d
    rw [atU_poly,values_push,atU_poly]
    rfl
  have hu : atU U (fun i => aeval (d (x i)) q) ≠ 0 := by
    rw [ht,hp,eval_push,Polynomial.eval₂_at_zero]
    exact fun hz => hq' ((algebraicIndependent_iff.mp hi) _ hz)
  have hv := hV {y | aeval (d y) q ≠ 0}
    (isOpen_ne_fun (poly_continuous q d hd') continuous_const) ((atU_ne_zero U).mp hu)
  exact (atU_ne_zero V (f := fun y => aeval (d y) q)).mpr hv ((ht V id).trans hq)

end

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {c : Y →L[ℝ] (ι → ℝ)} {S : Set Y} {m : ℕ}

/-- Real tangent directions at a maximal family lift to a single derivation
on the ultrapower. The differentiability test is local on S. -/
theorem AtMost.lift (h : AtMost c S m) (U : Ultrafilter I) (x v : I → Y)
    (hr : m ≤ rk (variation (values U (fun i => c (x i)))))
    (ht : ∀ᶠ i in (U : Filter I), ∀ (g : Y → ℝ) (L : Y →L[ℝ] ℝ),
      HasStrictFDerivAt g L (x i) → (∀ᶠ y in 𝓝 (x i), y ∈ S → g y = 0) → L (v i) = 0) :
    ∃ D : Dir (Ultra U), variation (values U (fun i => c (x i))) D =
      values U (fun i => c (v i)) := by
  suffices ∀ p : MvPolynomial ι ℝ, aeval (values U (fun i => c (x i))) p = 0 →
      lin p (values U (fun i => c (x i))) (values U (fun i => c (v i))) = 0 by
    obtain ⟨D,hD⟩ := direction_of_tangent _ _ this
    exact ⟨D,funext hD⟩
  intro p hp
  rw [← atU_lin,atU_eq_zero]
  have hc : ∀ j, Continuous (fun y => c y j) :=
    fun j => (continuous_apply j).comp c.continuous
  filter_upwards [ht,h.local_zero hc U x hr p hp] with i hi hz
  obtain ⟨L,hL,hf⟩ := strict_coord p c (x i)
  rw [← hf]
  exact hi _ _ hL hz

end Fuller.Algebraic
