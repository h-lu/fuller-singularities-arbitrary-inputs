module

public import Fuller.CountIncidence
public import Fuller.Radial

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

variable {I : Type} {S : Set (Lift n k r)} {m : ℕ}

theorem radial_secant (h : Radial S) {X : Lift n k r} (hx : X ∈ S) :
    secants S X (0,X.2) := by
  intro ε hε
  let w : Lift n k r := (0,X.2)
  obtain ⟨t,ht,ht'⟩ := exists_between (show 0 < ε / (‖w‖+1) by positivity)
  have hb := (lt_div_iff₀ (by positivity : 0 < ‖w‖+1)).mp ht'
  have he : scale (1+t) X - X = t • w := by
    apply Prod.ext
    · change X.1-X.1 = t • (0 : Jet n k r)
      simp
    · change (1+t) • X.2 - X.2 = t • X.2
      rw [add_smul,one_smul,add_sub_cancel_left]
  refine ⟨X,hx,scale (1+t) X,h _ (by positivity) hx,t,by simpa,?_,abs_pos.mpr ht.ne',?_,?_⟩
  · rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    nlinarith
  · rw [abs_of_pos ht]
    nlinarith [norm_nonneg w]
  · rw [he,show t • (0,X.2) = t • w from rfl,sub_self,norm_zero]
    exact mul_pos hε (abs_pos.mpr ht.ne')

theorem project_rank {K X Y Z : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    [FiniteDimensional K Y] [FiniteDimensional K Z]
    {f : X →ₗ[K] Y} {g : X →ₗ[K] Z} (h : ∀ x, g x = 0 → f x = 0)
    {x : X} (hx : f x = 0) (hg : g x ≠ 0) : rk f < rk g := by
  have he : rk (f.prod g) = rk g := rk_congr fun y => by simp; exact h y
  have hn : extra f g ≠ 0 := fun hz => hg (extra_zero_iff.mp hz x hx)
  rw [rk_prod] at he
  omega

theorem projected_rank (hr : Radial S) (hs : AtMost liftCoord S m)
    (U : Ultrafilter I) (x : I → Jet n k r)
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ projected S) :
    rk (variation (values U (fun i => jetCoord (x i)))) < m := by
  obtain ⟨p,hp⟩ := choose_eventually U (p := fun i p => ‖p‖ = 1 ∧ (x i,p) ∈ S) hx
  let y (i) : Lift n k r := (x i,p i)
  let w (i) : Lift n k r := (0,p i)
  let f := variation (values U (fun i => jetCoord (x i)))
  let g := variation (flat U y)
  change rk f < m
  have hh : ∀ Z, g Z = 0 → f Z = 0 := fun Z hz =>
    funext fun j => congrFun hz (.inl j)
  have hb : rk g ≤ m := hs U y (hp.mono fun _ hi => hi.2)
  by_contra! hn
  have hS : AtMost (liftCoord (n := n) (k := k) (r := r)).toContinuousLinearMap S m := hs
  obtain ⟨D,hD⟩ := hS.lift U y w (hn.trans (rk_mono hh)) (by
    filter_upwards [hp] with i hi f' L hf hz
    exact (radial_secant hr hi.2).kill hf hz)
  change g D = flat U w at hD
  have hf : f D = 0 := by
    funext j
    have h₁ := congrFun hD (.inl j)
    change f D j = atU U (fun _ => jetCoord (0 : Jet n k r) j) at h₁
    rw [map_zero] at h₁
    exact h₁
  have hg : g D ≠ 0 := by
    intro hz
    have he : values U (fun i => realCov (p i)) = 0 :=
      funext fun j => congrFun (hD.symm.trans hz) (.inr j)
    obtain ⟨i,hi,hz'⟩ := (hp.and ((values_eq_zero U).mp he)).exists
    exact one_ne_zero (hi.1.symm.trans (norm_eq_zero.mpr (realCov.map_eq_zero_iff.mp hz')))
  exact (project_rank hh hf hg).not_ge (hb.trans hn)

open MeasureTheory

theorem projected_size (hr : Radial S) (hs : AtMost liftCoord S m) (hm : 0 < m) :
    dimH (projected S) < m := by
  have hb : AtMost jetCoord (projected S) (m-1) := by
    intro I U x hx
    exact Nat.le_sub_one_of_lt (projected_rank hr hs U x hx)
  exact hb.dimH_le.trans_lt (by exact_mod_cast Nat.sub_lt hm Nat.one_pos)

theorem incidence_dimension (hn : 1 ≤ n) (hk : 1 ≤ k) (hk' : k+2 ≤ 2*n) :
    dimH (projected (incidence (n := n) (k := k) false (bound n k))) <
      finrank ℝ (Arrays n k (2+bound n k)) := by
  apply projected_size (incidence_radial _) (final_count hk hk')
  rw [array_slots,slots]
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,Finset.mem_range.mpr (by omega),?_⟩
  rw [Fintype.card_unique]
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos Nat.one_pos hn)

end Fuller.Algebraic
