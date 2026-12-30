module

public import Fuller.Small

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace SwitchSystem

variable {a b t x τ : ℝ} {g : ℝ → ℝ}

theorem Forward.mono (h : Forward τ a b) : τ * a ≤ τ * b := by
  have := h.mul
  linarith [abs_nonneg (b-a)]

theorem last_zero (hc : ContinuousOn g (uIcc a b)) (h : Forward τ a b)
    (h₀ : g a = 0) (h₁ : 0 ≤ g b) :
    ∃ x ∈ uIcc a b, g x = 0 ∧ ∀ t ∈ uIcc x b, 0 ≤ g t := by
  let Z := uIcc a b ∩ g ⁻¹' {0}
  have hs : Z ⊆ uIcc a b := inter_subset_left
  have hz : IsCompact Z := isCompact_uIcc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_uIcc isClosed_singleton) hs
  obtain ⟨x,hx,hmax⟩ := hz.exists_isMaxOn ⟨a,left_mem_uIcc,h₀⟩
    (f := fun t => τ*t) (by fun_prop)
  refine ⟨x,hx.1,hx.2,?_⟩
  intro t ht
  by_contra! ht'
  have hxb := (h.split hx.1).2
  have htb := (hxb.split ht).2
  have his := uIcc_subset_uIcc ht right_mem_uIcc
  have hst := his.trans (uIcc_subset_uIcc hx.1 right_mem_uIcc)
  obtain ⟨y,hy,hgy⟩ := intermediate_value_uIcc (hc.mono hst) (mem_uIcc_of_le ht'.le h₁)
  have hm : τ * y ≤ τ * x := hmax ⟨hst hy,hgy⟩
  have he := ((htb.split hy).1.mono).antisymm (hm.trans (hxb.split ht).1.mono)
  have hn : τ ≠ 0 := abs_pos.mp (by rw [h.unit]; exact one_pos)
  exact ht'.ne (by rw [mul_left_cancel₀ hn he,hgy])

theorem peak_stationary (ht : uIcc a b ∈ 𝓝 t) (hm : ∀ x ∈ uIcc a b, |g x| ≤ |g t|)
    {d : ℝ} (hd : HasDerivAt g d t) : d = 0 := by
  rcases le_total 0 (g t) with h|h
  · have hh : IsMaxOn g (uIcc a b) t := fun x hx =>
      (le_abs_self _).trans ((hm x hx).trans (abs_of_nonneg h).le)
    exact (hh.isLocalMax ht).hasDerivAt_eq_zero hd
  · have hh : IsMinOn g (uIcc a b) t := by
      intro x hx
      have hi := hm x hx
      rw [abs_of_nonpos h] at hi
      change g t ≤ g x
      linarith [neg_le_abs (g x)]
    exact (hh.isLocalMin ht).hasDerivAt_eq_zero hd

theorem uIcc_interior (ht : t ∈ uIcc a b) (ha : t ≠ a) (hb : t ≠ b) : uIcc a b ∈ 𝓝 t := by
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at ht ⊢
    exact Icc_mem_nhds (lt_of_le_of_ne ht.1 ha.symm) (lt_of_le_of_ne ht.2 hb)
  · rw [uIcc_of_ge h] at ht ⊢
    exact Icc_mem_nhds (lt_of_le_of_ne ht.1 hb.symm) (lt_of_le_of_ne ht.2 ha)

end SwitchSystem
end Fuller
