module

public import Fuller.Mixed

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
variable {n : ℕ}

def mon (m : Multiset (Fin n)) (x : E n) : ℝ := (m.map fun i => x i).prod

@[simp] theorem mon_zero (x : E n) : mon 0 x = 1 := by simp [mon]

theorem mon_cons (j : Fin n) (m : Multiset (Fin n)) :
    mon (j ::ₘ m) = fun x => (EuclideanSpace.proj j : E n →L[ℝ] ℝ) x * mon m x := by
  funext x
  simp [mon]

theorem mon_smooth (m : Multiset (Fin n)) : ContDiff ℝ ∞ (mon m) := by
  induction m using Multiset.induction_on with
  | empty =>
    rw [show mon (n := n) 0 = fun _ => 1 from funext mon_zero]
    exact contDiff_const
  | cons j m ih =>
    rw [mon_cons]
    exact (EuclideanSpace.proj j).contDiff.mul ih

theorem proj_axis (i j : Fin n) :
    (EuclideanSpace.proj j : E n →L[ℝ] ℝ) (axis i) = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℝ i 1 j

theorem mon_axis (m : Multiset (Fin n)) (x : E n) (i : Fin n) :
    fderiv ℝ (mon m) x (axis i) = (m.count i : ℝ) * mon (m.erase i) x := by
  induction m using Multiset.induction_on with
  | empty => simp [show mon (n := n) 0 = fun _ => 1 from funext mon_zero]
  | cons j m ih =>
    let P : E n →L[ℝ] ℝ := EuclideanSpace.proj j
    rw [mon_cons, fderiv_fun_mul P.differentiableAt ((mon_smooth m).differentiable (by simp) x),
      P.hasFDerivAt.fderiv, add_apply, smul_apply, smul_apply, ih]
    change x j * _ + _ * (EuclideanSpace.proj j : E n →L[ℝ] ℝ) (axis i) = _
    rw [proj_axis]
    by_cases he : j = i
    · subst j
      rw [Multiset.erase_cons_head, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, ite_eq_left rfl]
      by_cases hi : i ∈ m
      · have hh : x i * mon (m.erase i) x = mon m x :=
          Multiset.prod_map_erase (f := fun j => x j) hi
        rw [mul_left_comm, hh]
        ring
      · simp [Multiset.count_eq_zero.mpr hi]
    · rw [Multiset.erase_cons_tail m he, Multiset.count_cons_of_ne (Ne.symm he), mon_cons,
        ite_eq_right he]
      change x j * _ + _ * _ = _ * (x j * _)
      ring

def monoTerm (m : Multiset (Fin n)) (v : E n) (x : E n) := mon m x • v

theorem monoTerm_smooth (m : Multiset (Fin n)) (v : E n) : ContDiff ℝ ∞ (monoTerm m v) :=
  (mon_smooth m).smul contDiff_const

theorem diffList_append (g : E n → E n) (l s : List (Fin n)) :
    diffList g (l ++ s) = diffList (diffList g s) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, diffList, ih]

theorem diffList_cons_mono (i : Fin n) (l : List (Fin n)) (m : Multiset (Fin n)) (v : E n) :
    diffList (monoTerm m v) (i :: l) =
      diffList (monoTerm (m.erase i) ((m.count i : ℝ) • v)) l := by
  have h₁ : diffList (monoTerm m v) [i] = monoTerm (m.erase i) ((m.count i : ℝ) • v) := by
    funext x
    simp only [diffList]
    unfold monoTerm
    rw [fderiv_smul_const ((mon_smooth m).differentiable (by simp) x), ContinuousLinearMap.smulRight_apply,
      mon_axis, mul_smul, smul_comm]
  rw [← h₁, ← diffList_append]
  exact funext fun x => diffList_perm isOpen_univ (monoTerm_smooth m v).contDiffOn
    (show (i :: l).Perm (l ++ [i]) from List.perm_append_comm (l₁ := [i])) (mem_univ x)

theorem diffList_zero (l : List (Fin n)) :
    diffList (fun _ : E n => (0 : E n)) l = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [diffList, ih]

/-- At and above the degree of a monomial only the matching multiset can
give a nonzero partial, with a nonzero scalar coefficient. -/
theorem diffList_monomial (l : List (Fin n)) (m : Multiset (Fin n)) (h : m.card ≤ l.length) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v x, diffList (monoTerm m v) l x =
      if (l : Multiset (Fin n)) = m then c • v else 0 := by
  induction l generalizing m with
  | nil =>
    have h₀ : m = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst m
    exact ⟨1, one_ne_zero, fun v x => by simp [diffList, monoTerm]⟩
  | cons i l ih =>
    by_cases hi : i ∈ m
    · have hle : (m.erase i).card ≤ l.length := by
        rw [Multiset.card_erase_of_mem hi, Nat.pred_eq_sub_one]
        rw [List.length_cons] at h
        omega
      obtain ⟨c,hc,he⟩ := ih _ hle
      have hn : (m.count i : ℝ) ≠ 0 := by exact_mod_cast (Multiset.count_pos.mpr hi).ne'
      refine ⟨c * m.count i, mul_ne_zero hc hn, fun v x => ?_⟩
      have heq : ((i :: l) : Multiset (Fin n)) = m ↔ (l : Multiset (Fin n)) = m.erase i := by
        constructor
        · intro hh
          rw [← hh]
          simp
        · intro hh
          change i ::ₘ (↑l : Multiset (Fin n)) = _
          rw [hh, Multiset.cons_erase hi]
      rw [diffList_cons_mono, he, if_congr heq rfl rfl, mul_smul]
    · refine ⟨1, one_ne_zero, fun v x => ?_⟩
      have hne : ((i :: l) : Multiset (Fin n)) ≠ m := by
        intro he
        exact hi (he ▸ (by simp : i ∈ ((i :: l) : Multiset (Fin n))))
      rw [diffList_cons_mono, ite_eq_right hne, Multiset.count_eq_zero.mpr hi, Nat.cast_zero, zero_smul,
        show monoTerm (m.erase i) 0 = (fun _ => 0) by funext; simp [monoTerm],
        diffList_zero]

end Geometry
end Fuller
