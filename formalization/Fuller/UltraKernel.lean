module

public import Fuller.UltraData

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {I : Type} {n k r : ℕ} (U : Ultrafilter I)

open scoped Pointwise

theorem choose_eventually {X : Type} [Nonempty X] {p : I → X → Prop}
    (h : ∀ᶠ i in (U : Filter I), ∃ x, p i x) :
    ∃ f : I → X, ∀ᶠ i in (U : Filter I), p i (f i) := by
  classical
  choose! f hf using (show ∀ i, (∃ x, p i x) → ∃ x, p i x from fun _ hi => hi)
  exact ⟨f,h.mono hf⟩

theorem all_eventually {X : Type} [Nonempty X] {p : I → X → Prop}
    (h : ∀ f : I → X, ∀ᶠ i in (U : Filter I), p i (f i)) :
    ∀ᶠ i in (U : Filter I), ∀ x, p i x := by
  by_contra hn
  have he : ∀ᶠ i in (U : Filter I), ∃ x, ¬p i x :=
    (Ultrafilter.eventually_not.mpr hn).mono fun _ hi => not_forall.mp hi
  obtain ⟨z,hz⟩ := choose_eventually U he
  exact Ultrafilter.eventually_not.mp hz (h z)

theorem values_line (v w : I → VecK ℝ k) (h : values U v ∈ Ultra U ∙ values U w) :
    ∀ᶠ i in (U : Filter I), v i ∈ ℝ ∙ w i := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  obtain ⟨t,rfl⟩ : ∃ t : I → ℝ, atU U t = c := Germ.inductionOn c fun t => ⟨t,rfl⟩
  rw [← values_smul,values_eq] at hc
  exact hc.mono fun i hi => Submodule.mem_span_singleton.mpr ⟨t i,hi⟩

variable (a : I → DataK ℝ n k)

theorem values_kernel (z : I → VecK ℝ k) :
    values U z ∈ (dataU U a).H.ker ↔ ∀ᶠ i in (U : Filter I), z i ∈ (a i).H.ker := by
  rw [DataK.in_kernel]
  constructor
  · intro h
    simp only [DataK.in_kernel]
    apply all_eventually U
    intro y
    rw [← atU_eq_zero U,atU_gamma,values_inc,values_inc]
    exact h _
  · intro h y
    obtain ⟨f,rfl⟩ := values_surj U y
    rw [← values_inc,← values_inc,← atU_gamma,atU_eq_zero]
    exact h.mono fun i hi => ((a i).in_kernel _).mp hi _

theorem regular_down (h : (dataU U a).nullity = 0) :
    ∀ᶠ i in (U : Filter I), (a i).nullity = 0 := by
  have he : ∀ᶠ i in (U : Filter I), ∀ z ∈ (a i).H.ker, z = (0 : VecK ℝ k) := by
    apply all_eventually U
    intro z
    by_cases hz : values U z ∈ (dataU U a).H.ker
    · exact ((values_eq_zero U).mp (subspace_zero h hz)).mono fun _ hi _ => hi
    · rw [values_kernel] at hz
      exact (Ultrafilter.eventually_not.mpr hz).mono fun _ hi hi' => (hi hi').elim
  exact he.mono fun _ hi => Submodule.finrank_eq_zero.mpr (bot_unique fun z hz => hi z hz)

theorem simple_down (h : (dataU U a).nullity = 1) :
    ∀ᶠ i in (U : Filter I), (a i).nullity = 1 := by
  obtain ⟨x,hx,hn⟩ := nonzero_member (show 0 < finrank (Ultra U) (dataU U a).H.ker by
    change 0 < (dataU U a).nullity; omega)
  obtain ⟨e,rfl⟩ := values_surj U x
  have hl := eq_span_singleton_of_mem_of_finrank_eq_one h hx hn
  have he : ∀ᶠ i in (U : Filter I), ∀ z ∈ (a i).H.ker, z ∈ ℝ ∙ e i := by
    apply all_eventually U
    intro z
    by_cases hz : values U z ∈ (dataU U a).H.ker
    · rw [hl] at hz
      exact (values_line U z e hz).mono fun _ hi _ => hi
    · rw [values_kernel] at hz
      exact (Ultrafilter.eventually_not.mpr hz).mono fun _ hi hi' => (hi hi').elim
  filter_upwards [he,(values_kernel U a e).mp hx,(values_ne_zero U).mp hn] with i hi hi' hn'
  have heq : (a i).H.ker = ℝ ∙ e i := le_antisymm (fun z hz => hi z hz)
    ((Submodule.span_singleton_le_iff_mem ..).mpr hi')
  rw [DataK.nullity,heq,finrank_span_singleton hn']

end Fuller.Algebraic
