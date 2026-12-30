module

public import Fuller.Root

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open scoped Pointwise
namespace DataK
variable {K : Type} [Field K] [Algebra ℝ K] [LinearOrder K] [IsStrictOrderedRing K]
  {n k s : ℕ} {a : DataK K n k} {w v : VecK K k} {D : Dir K}

/-- The initial count, with the extra equation in odd control dimension.
This includes all ranks of the value map. -/
theorem Start.initial (h : a.Start w) (hk : k + 2 ≤ 2*n) :
    k + 1 + k%2 ≤ a.missing 0 + a.missing 1 + a.missing 2 := by
  have hp := h.costate
  have hv := h.center.compat
  have hm := h.switching.value_loss hp
  by_cases hw : a.W w = 0
  · exact Nat.le_add_right_of_le (static_initial h.switching hv hp hw hk)
  have hd := hv.first_loss hp hw
  by_cases h₀ : a.nullity = 0
  · have := nonsingular_loss hv hp hw h₀ (h.regular h₀)
    have := regular_even h₀
    omega
  by_cases h₁ : a.nullity = 1 ∧ a.missing 1 ≤ a.nullity
  · obtain ⟨e,u,he⟩ := h.endpoint h₁.1
    by_cases hc : a.C e ∈ K ∙ a.W w
    · have hl := low_rank hv hp (hv.controlled hp hw h₁.2) he.kernel he.axis.ne_zero hc
      have hq := a.rank_add
      have := h.switching.extra_value hp (by omega) (by omega)
      omega
    obtain ⟨hu,hn,_⟩ := he.independence hv hw hc
    have := he.loss hp hn hu
    omega
  omega

theorem Start.moving (h : a.Start w) (hk : k + 2 ≤ 2*n) (hs : 2 ≤ s)
    (hm : a.Motion s D v) (hw : a.W v ≠ 0) (ht : a.missing s = 0) : False := by
  have hv := hm.compat (by omega) h.switching
  have hp := h.costate
  have hb : a.missing 1 ≤ a.nullity :=
    (hm.shortage le_rfl (by omega) hw ht).trans (hv.room (by decide))
  have hf : a.FreeControlled v := hv.controlled hp hw hb
  have hn {z} := hm.no_collinear hk hv hp hw ht hf (z := z)
  have hd : a.nullity = 1 := by
    by_cases hz : a.nullity = 0
    · have he := nullity_zero hz hv h.center.compat
      have hu : OnSphere v := he.symm ▸ h.regular hz
      have := nonsingular_loss hv hp hw hz hu
      omega
    by_contra! hd
    obtain ⟨z,hz',hne⟩ := nonzero_member (show 0 < finrank K a.H.ker by
      change 0 < a.nullity; omega)
    exact hn hz' hne (hv.collinear hp hw hb (by omega) hz')
  obtain ⟨e,u,he⟩ := h.endpoint hd
  have hc := hn he.kernel he.axis.ne_zero
  have h₂ : a.missing 2 ≤ extra (a.low 3) (variation v) := hm.shortage (by decide) hs hw ht
  obtain ⟨hu,he',_⟩ := he.independence hv hw hc
  have hl := he.loss hp he' hu
  have hvu : v ≠ u := by
    intro h'
    have hz : extra (a.low 3) (variation v) = 0 :=
      extra_zero fun Z hZ => by rw [h']; exact he.fixed Z (a.low_mono (by decide) hZ)
    omega
  have hr := hm.rate hs h.center.compat he.kernel
  have := he.loss_pair hp hv hw hc hr hvu
  have := hv.room (r := 3) (by decide)
  omega

theorem Start.static (h : a.Start w) (hk : 1 ≤ k) (hk' : k + 2 ≤ 2*n) (hs : 2 ≤ s)
    (hm : a.Motion s D v) (hw : a.W v = 0) :
    2*n ≤ a.missing 0 + a.missing 1 + a.missing 2 := by
  by_contra! hn
  have hv := hm.compat (by omega) h.switching
  have hp := h.costate
  have he := hm.static_equality hs hw h.switching hp hv hk hk' hn
  have hu : ¬ OnSphere v := fun hu => (reserve_sphere hu a).ne he.full
  have hd := he.controlled.small_nullity hp hv hw he.small
  by_cases hz : a.nullity = 0
  · exact hu ((nullity_zero hz hv h.center.compat).symm ▸ h.regular hz)
  obtain ⟨e,u,hr⟩ := h.endpoint (by omega)
  have hf {z} := he.controlled.no_joint hp hv hw he.small (z := z)
  have hc : a.C e ≠ 0 := fun h' => hr.axis.ne_zero (hf hr.kernel h')
  have hvu : a.W u ≠ 0 := by
    intro h'
    have hh := a.W_sub u v
    rw [h',hw,sub_zero] at hh
    have heq := sub_eq_zero.mp (hf (hr.compat.sub hv) hh.symm)
    exact hu (heq ▸ hr.sphere)
  have := hr.loss hp hc hvu
  have := he.second
  omega

/-- At codimension below 2n, a total direction on the lower array therefore
forces a loss in the next array. -/
theorem Start.drop (h : a.Start w) (hk : 1 ≤ k) (hk' : k + 2 ≤ 2*n) (hs : 3 ≤ s)
    (hm : a.Motion s D v) (hd : a.deficit s < 2*n) : 1 ≤ a.missing s := by
  by_cases hw : a.W v = 0
  · exact (hd.not_ge ((h.static hk hk' (by omega) hm hw).trans (a.through_two hs))).elim
  exact Nat.pos_of_ne_zero (h.moving hk' (by omega) hm hw)

end DataK
end Fuller.Algebraic
