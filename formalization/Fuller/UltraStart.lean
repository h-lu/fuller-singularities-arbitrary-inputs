module

public import Fuller.UltraKernel

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {I : Type} {n k r : ℕ} (U : Ultrafilter I)

variable (a : I → DataK ℝ n k) (w : I → VecK ℝ k)

theorem compatible_up (h : ∀ᶠ i in (U : Filter I), (a i).Compat (w i)) :
    (dataU U a).Compat (values U w) := by
  rw [DataK.compat_iff]
  intro z
  obtain ⟨y,rfl⟩ := values_surj U z
  rw [← values_aff,← values_inc,← atU_gamma,atU_eq_zero]
  exact h.mono fun i hi => ((a i).compat_iff _).mp hi _

theorem center_up (h : ∀ᶠ i in (U : Filter I), (a i).Center (w i)) :
    (dataU U a).Center (values U w) := by
  refine ⟨compatible_up U a w (h.mono fun i hi => hi.compat),fun z hz => ?_⟩
  obtain ⟨y,rfl⟩ := values_surj U z
  rw [← atU_row,atU_eq_zero]
  filter_upwards [h,(values_kernel U a y).mp hz] with i hi hi'
  exact hi.orthogonal _ hi'

theorem root_up (e u : I → VecK ℝ k) (hd : (dataU U a).nullity = 1)
    (h : ∀ᶠ i in (U : Filter I), (a i).Root (w i) (e i) (u i)) :
    (dataU U a).Root (values U w) (values U e) (values U u) := by
  refine ⟨hd,(values_sphere U _).mpr (h.mono fun _ hi => hi.axis),
    (values_kernel U a e).mpr (h.mono fun _ hi => hi.kernel),
    center_up U a w (h.mono fun _ hi => hi.center),?_,
    (values_sphere U _).mpr (h.mono fun _ hi => hi.sphere),?_⟩
  · obtain ⟨t,ht⟩ := choose_eventually U (p := fun i t => u i = w i + t • e i)
      (h.mono fun _ hi => hi.onLine)
    exact ⟨atU U t,(values_eq U).mpr ht⟩
  · rw [← atU_rate,atU_eq_zero]
    exact h.mono fun _ hi => hi.vanishes

theorem start_up (h : ∀ᶠ i in (U : Filter I), (a i).Start (w i)) :
    (dataU U a).Start (values U w) := by
  refine ⟨?_,?_,center_up U a w (h.mono fun _ hi => hi.center),?_,?_⟩
  · intro hz
    have he : values U (fun i => (a i).p) = 0 := row_eq_zero.mp hz
    obtain ⟨i,hi,hp⟩ := (h.and ((values_eq_zero U).mp he)).exists
    exact hi.costate (row_eq_zero.mpr hp)
  · intro z
    obtain ⟨y,rfl⟩ := values_surj U z
    rw [← values_C,← atU_P,atU_eq_zero]
    exact h.mono fun i hi => hi.switching (y i)
  · intro hd
    apply (values_sphere U _).mpr
    filter_upwards [h,regular_down U a hd] with i hi hi'
    exact hi.regular hi'
  · intro hd
    have he : ∀ᶠ i in (U : Filter I), ∃ p : VecK ℝ k × VecK ℝ k, (a i).Root (w i) p.1 p.2 := by
      filter_upwards [h,simple_down U a hd] with i hi hi'
      obtain ⟨e,u,hu⟩ := hi.endpoint hi'
      exact ⟨(e,u),hu⟩
    obtain ⟨p,hp⟩ := choose_eventually U he
    exact ⟨_,_,root_up U a w (fun i => (p i).1) (fun i => (p i).2) hd hp⟩

end Fuller.Algebraic
