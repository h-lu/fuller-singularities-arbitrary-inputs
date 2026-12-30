module

public import Fuller.Monomial
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
variable {n k r : ℕ}

theorem index_ext {I J : Index n r} (h : I.2.toMultiset = J.2.toMultiset) : I = J := by
  rcases I with ⟨i,I⟩
  rcases J with ⟨j,J⟩
  change I.toMultiset = J.toMultiset at h
  have he : i = j := Fin.ext (I.2.symm.trans ((congrArg Multiset.card h).trans J.2))
  subst j
  exact congrArg (Sigma.mk i) (Sym.ext h)

theorem mixed_monomial (I J : Index n r) (h : J.1.val ≤ I.1.val) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v x, mixed (monoTerm J.2.toMultiset v) x I =
      if I.2.toMultiset = J.2.toMultiset then c • v else 0 := by
  let l := I.2.toMultiset.sort
  have he : (l : Multiset (Fin n)) = I.2.toMultiset := Multiset.sort_eq _ _
  have hh : J.2.toMultiset.card ≤ l.length := by
    rw [← Multiset.coe_card, he]
    change J.2.val.card ≤ I.2.val.card
    rw [I.2.2, J.2.2]
    exact h
  obtain ⟨c,hc,hc'⟩ := diffList_monomial l _ hh
  refine ⟨c,hc,fun v x => ?_⟩
  exact (mixed_eq_list isOpen_univ (monoTerm_smooth _ v).contDiffOn I l he (mem_univ x)).trans
    (by simpa only [he] using hc' v x)

/-- Each parameter is a coefficient of an ordinary coordinate monomial.
No factorial is built into the jet indexing. -/
def polynomial (n k r : ℕ) (i : Fin (k+1)) : Arrays n k r →ₗ[ℝ] E n → E n where
  toFun A x := ∑ I : Index n r, monoTerm I.2.toMultiset (A i I) x
  map_add' A B := by
    funext x
    simp [monoTerm,smul_add,Finset.sum_add_distrib]
  map_smul' a A := by
    funext x
    simp [monoTerm,smul_comm _ a,Finset.smul_sum]

theorem polynomial_smooth (i : Fin (k+1)) (A : Arrays n k r) :
    ContDiff ℝ ∞ (polynomial n k r i A) :=
  ContDiff.sum fun _ _ => monoTerm_smooth _ _

theorem mixed_add {f g : E n → E n} {x : E n}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (I : Index n r) :
    mixed (f + g) x I = mixed f x I + mixed g x I := by
  unfold mixed
  dsimp only
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  rfl

theorem mixed_smul {f : E n → E n} {x : E n} (hf : ContDiffAt ℝ ∞ f x) (a : ℝ)
    (I : Index n r) : mixed (a • f) x I = a • mixed f x I := by
  unfold mixed
  dsimp only
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp))]
  rfl

theorem mixed_polynomial (i : Fin (k+1)) (A : Arrays n k r) (x : E n) (I : Index n r) :
    mixed (polynomial n k r i A) x I =
      ∑ J : Index n r, mixed (monoTerm J.2.toMultiset (A i J)) x I := by
  change mixed (fun z => ∑ J : Index n r, monoTerm J.2.toMultiset (A i J) z) x I = _
  unfold mixed
  dsimp only
  rw [iteratedFDeriv_fun_sum_apply
    (f := fun J : Index n r => monoTerm J.2.toMultiset (A i J))
    (fun j _ => (monoTerm_smooth _ _).contDiffAt.of_le (by simp)),sum_apply]

def translateLinear (x : E n) : Arrays n k r →ₗ[ℝ] Arrays n k r where
  toFun A i I := mixed (polynomial n k r i A) x I
  map_add' A B := by
    funext i I
    rw [map_add]
    exact mixed_add (polynomial_smooth i A).contDiffAt (polynomial_smooth i B).contDiffAt I
  map_smul' c A := by
    funext i I
    rw [map_smul]
    exact mixed_smul (polynomial_smooth i A).contDiffAt c I

/-- Triangularity in decreasing degree gives all jet directions at *every*
point of a box. -/
theorem translate_injective (x : E n) :
    Function.Injective (translateLinear (r := r) (k := k) x) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun A hA => ?_
  funext i I
  by_contra hI
  let S := Finset.univ.filter (fun J => A i J ≠ 0)
  have hS : S.Nonempty := ⟨I,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩⟩
  obtain ⟨J, hJ, hmax⟩ := S.exists_max_image (fun J => J.1.val) hS
  have hne := (Finset.mem_filter.mp hJ).2
  have he : mixed (polynomial n k r i A) x J = 0 :=
    congrArg (fun E : Arrays n k r => E i J) hA
  rw [mixed_polynomial, Finset.sum_eq_single J] at he
  · obtain ⟨c,hc,hv⟩ := mixed_monomial J J le_rfl
    rw [hv, ite_eq_left rfl] at he
    exact (smul_ne_zero hc hne) he
  · intro L hL hLJ
    by_cases hv : A i L = 0
    · rw [hv, show monoTerm L.2.toMultiset 0 = 0 from funext fun z => by simp [monoTerm]]
      simp [mixed]
    · have hle := hmax L (Finset.mem_filter.mpr ⟨hL,hv⟩)
      obtain ⟨_,_,hh⟩ := mixed_monomial J L hle
      rw [hh, ite_eq_right (fun h => hLJ (index_ext h.symm))]
  · exact fun h => (h (Finset.mem_univ _)).elim

def translateCLM (x : E n) : Arrays n k r →L[ℝ] Arrays n k r :=
  LinearMap.toContinuousLinearMap (translateLinear x)

theorem translate_smooth : ContDiff ℝ ∞ (translateCLM (n := n) (k := k) (r := r)) := by
  rw [contDiff_clm_apply_iff]
  intro A
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun I => ?_
  exact contDiffOn_univ.mp (mixed_smooth isOpen_univ (polynomial_smooth i A).contDiffOn I)

end Geometry
end Fuller
