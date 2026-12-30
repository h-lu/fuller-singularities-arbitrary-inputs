module

public import Fuller.SecondLoss
public import Fuller.Parity

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

namespace DataK
variable {K : Type} [Field K] {n k s r : ℕ} (a : DataK K n k)

open scoped Pointwise

/-- A signed endpoint, chosen only after the product equation is known. -/
structure Root (w e u : VecK K k) : Prop where
  simple : a.nullity = 1
  axis : OnSphere e
  kernel : e ∈ a.H.ker
  center : a.Center w
  onLine : ∃ t : K, u = w + t • e
  sphere : OnSphere u
  vanishes : a.rate e w u = 0

/-- The algebraic consequences of the initial locus used in the count. -/
structure Start (w : VecK K k) : Prop where
  costate : a.P ≠ 0
  switching : a.Switching
  center : a.Center w
  regular : a.nullity = 0 → OnSphere w
  endpoint : a.nullity = 1 → ∃ e u, a.Root w e u

variable {a} {e w u v : VecK K k}

theorem Root.compat (h : a.Root w e u) : a.Compat u := by
  obtain ⟨t,rfl⟩ := h.onLine
  exact h.center.compat.add (a.H.ker.smul_mem t h.kernel)

theorem Root.shift (h : a.Root w e u) (hv : a.Compat v) :
    ∃ c : K, a.W u = a.W v + c • a.C e := by
  obtain ⟨c,hc⟩ := nullity_one h.simple h.axis h.kernel (h.compat.sub hv)
  exact ⟨c,by rw [← map_smul,hc,← W_sub,add_sub_cancel]⟩

theorem Root.independence (h : a.Root w e u) (hv : a.Compat v) (hw : a.W v ≠ 0)
    (hc : a.C e ∉ K ∙ a.W v) :
    a.W u ≠ 0 ∧ a.C e ≠ 0 ∧ a.W (u+e) ∉ K ∙ a.W u := by
  obtain ⟨φ,hφ,hφ'⟩ := choose_dual hw hc 1 0
  obtain ⟨c,hu⟩ := h.shift hv
  have he : φ (a.W u) = 1 := by rw [hu,map_add,map_smul,hφ,hφ',smul_zero,add_zero]
  have hn : a.C e ≠ 0 := fun hz => hc (hz ▸ Submodule.zero_mem _)
  refine ⟨fun hz => zero_ne_one (by rw [hz,map_zero] at he; exact he),hn,?_⟩
  intro hm
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hm
  rw [W_add] at ht
  have ht' := congrArg φ ht
  rw [map_smul,map_add,he,hφ',smul_eq_mul,mul_one,add_zero] at ht'
  rw [ht',one_smul] at ht
  exact hn (add_left_cancel (by rw [add_zero,ht.symm]))

variable [Algebra ℝ K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Root.fixed (h : a.Root w e u) (Z : Dir K) (hz : a.low 2 Z = 0) :
    variation u Z = 0 := by
  obtain ⟨t,rfl⟩ := h.onLine
  exact h.center.fixed_end h.simple h.axis h.kernel h.sphere hz

theorem Root.constraint (h : a.Root w e u) (Z : Dir K) (hz : a.low 2 Z = 0) :
    a.topRate e w (dBlock (a.b 2) Z) (a.W u) = 0 :=
  rate_constraint h.vanishes (fun _ => fixed_axis h.simple h.axis h.kernel)
    (fun _ => h.center.fixed) h.fixed Z hz

theorem Root.loss (h : a.Root w e u) (hp : a.P ≠ 0)
    (he : a.C e ≠ 0) (hw : a.W u ≠ 0) : 1 ≤ a.missing 2 :=
  second_loss hp he hw h.constraint

theorem Root.loss_pair (h : a.Root w e u) (hp : a.P ≠ 0)
    (hv : a.Compat v) (hw : a.W v ≠ 0) (hc : a.C e ∉ K ∙ a.W v)
    (hr : a.rate e w v = 0) (hn : v ≠ u) : 2 ≤ a.missing 2 := by
  obtain ⟨hu,he,h₁⟩ := h.independence hv hw hc
  have hh := a.rate_zero_line e w u v h.vanishes hr h.simple h.axis h.kernel h.compat hv hn
  refine second_loss_two hp he hu h₁ h.constraint (rate_constraint hh
    (fun _ => fixed_axis h.simple h.axis h.kernel) (fun _ => h.center.fixed) ?_)
  intro Z hz
  rw [d_add,h.fixed Z hz,fixed_axis h.simple h.axis h.kernel hz,zero_add]

end DataK
end Fuller.Algebraic
