module

public import Fuller.Arc

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace SwitchSystem
open Geometry
open scoped RealInnerProductSpace Interval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}
  {S : SwitchSystem X k} {u : ℝ → E k} {γ : ℝ → X} {z : X} {v : E k}
  {a b t : ℝ}

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y}

/-- Differential of an observable along the frozen-control phase field. -/
def L (S : SwitchSystem X k) (g : X → Y) (z : X) (v : E k) : Y :=
  fderiv ℝ g z (S.V z v)

def row (S : SwitchSystem X k) (g : X → Y) (z : X) : E k →L[ℝ] Y :=
  (fderiv ℝ g z).comp (S.B z)

theorem L_add (S : SwitchSystem X k) (g : X → Y) (z : X) (v w : E k) :
    S.L g z (v+w) = S.L g z v + S.row g z w := by
  simp [L,V,row,add_assoc]

theorem Ready.L_smooth (hr : S.Ready z) (hg : ContDiffAt ℝ ∞ g z) (v : E k) :
    ContDiffAt ℝ ∞ (Function.uncurry (S.L g)) (z,v) :=
  ((hg.fderiv_right (by simp)).comp _ contDiffAt_fst).clm_apply (hr.flow v)

theorem Ready.dL {w : X → E k} (hr : S.Ready z) (hg : ContDiffAt ℝ ∞ g z)
    (hw : ContDiffAt ℝ ∞ w z) : ContDiffAt ℝ ∞ (fun y => S.L g y (w y)) z :=
  (hg.fderiv_right (by simp)).clm_apply (hr.loop hw)

theorem Ready.row_smooth (hr : S.Ready z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (S.row g) z := (hg.fderiv_right (by simp)).clm_comp hr.dB

theorem subinterval_length {x y : ℝ} (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) :
    |y - x| ≤ |b - a| := by
  rw [mem_uIcc] at hx hy
  rw [abs_sub_le_iff]
  have h := le_abs_self (b-a)
  have h' := neg_le_abs (b-a)
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> constructor <;> linarith

theorem near_segment {p : ℝ → Prop} (ht : t ∈ uIcc a b) (h : ∀ᶠ x in 𝓝[uIcc a b] t, p x) :
    ∀ᶠ c in 𝓝[uIcc a b] t, ∀ x ∈ uIcc t c, p x := by
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hd),self_mem_nhdsWithin] with c hc hc' x hx
  apply hs
  refine ⟨?_,uIcc_subset_uIcc ht hc' hx⟩
  rw [Metric.mem_ball,Real.dist_eq] at hc ⊢
  exact lt_of_le_of_lt (subinterval_length left_mem_uIcc hx) hc

theorem Arc.near {p : X → Prop} (h : S.Arc γ u a b) (ht : t ∈ uIcc a b)
    (hp : ∀ᶠ z in 𝓝 (γ t), p z) :
    ∀ᶠ c in 𝓝[uIcc a b] t, ∀ x ∈ uIcc t c, p (γ x) :=
  near_segment ht ((h.ac.continuousOn t ht).eventually hp)

end SwitchSystem
end Fuller
