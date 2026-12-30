module

public import Fuller.Gap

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

variable {e : X → E k}

/-- Local trivialization of a simple kernel. -/
structure Simple (S : SwitchSystem X k) (e : X → E k) (z : X) : Prop extends S.Ready z where
  de : ContDiffAt ℝ ∞ e z
  dim : nullity (S.H z) = 1
  unit : ‖e z‖ = 1
  ker : S.H z (e z) = 0

theorem simple_near (hr : ∀ᶠ y in 𝓝 z, S.Ready y) (hd : nullity (S.H z) = 1) :
    ∃ e : X → E k, ∀ᶠ y in 𝓝 z, S.Simple e y := by
  obtain ⟨e₀,he,hk⟩ := kernel_unit hd
  have h := hr.self_of_nhds
  refine ⟨unitAxis e₀ ∘ S.H,?_⟩
  filter_upwards [hr,h.dH.continuousAt.eventually (near_axis h.skew hd he hk)] with y hy hne
  obtain ⟨h₁,h₂,h₃⟩ := hne.2 hy.skew
  exact ⟨hy,hne.1.comp y hy.dH,h₃,h₁,h₂⟩

def J (S : SwitchSystem X k) (e : X → E k) (z : X) := pseudo (S.H z) (e z)
def w (S : SwitchSystem X k) (e : X → E k) (z : X) := S.J e z (S.a z)
def α (S : SwitchSystem X k) (e : X → E k) (z : X) : ℝ := ⟪e z,S.a z⟫
def ν (e : X → E k) (z : X) (v : E k) : ℝ := ⟪e z,v⟫
def s (S : SwitchSystem X k) (e : X → E k) (z : X) : ℝ := ⟪e z,S.h z⟫
def bRate (S : SwitchSystem X k) (e : X → E k) (z : X) := S.L (S.α e) z (S.w e z)
def cRate (S : SwitchSystem X k) (e : X → E k) (z : X) := S.row (S.α e) z (e z)
def ρ (S : SwitchSystem X k) (e : X → E k) (z : X) := Real.sqrt (1 - ‖S.w e z‖^2)
def along (S : SwitchSystem X k) (e : X → E k) (z : X) (l : ℝ) := S.w e z + l • e z

theorem Simple.dJ (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.J e) z :=
  (pseudo_smooth (augment_invertible h.skew h.dim h.unit h.ker)).comp z
    (f := fun y => (S.H y,e y)) (h.dH.prodMk h.de)

theorem Simple.dw (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.w e) z := h.dJ.clm_apply h.da
theorem Simple.dα (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.α e) z := h.de.inner ℝ h.da
theorem Simple.ds (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.s e) z := h.de.inner ℝ h.dh
theorem Simple.db (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.bRate e) z := h.toReady.dL h.dα h.dw
theorem Simple.dc (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.cRate e) z :=
  (h.toReady.row_smooth h.dα).clm_apply h.de

theorem Simple.JH (h : S.Simple e z) (v : E k) :
    S.J e z (S.H z v) = v - ν e z v • e z :=
  (pseudo_spec h.skew h.dim h.unit h.ker v).2.2

theorem Simple.orth (h : S.Simple e z) : ⟪e z,S.w e z⟫ = 0 :=
  (pseudo_spec h.skew h.dim h.unit h.ker (S.a z)).2.1

theorem Simple.dh_w (h : S.Simple e z) : S.dh z (S.w e z) = S.α e z • e z := by
  rw [SwitchSystem.dh,w,J,(pseudo_spec h.skew h.dim h.unit h.ker (S.a z)).1,sub_sub_cancel]
  rfl

theorem Simple.dh_along (h : S.Simple e z) (l : ℝ) :
    S.dh z (S.along e z l) = S.α e z • e z := by
  rw [SwitchSystem.dh,along,map_add,map_smul,h.ker,smul_zero,add_zero]
  exact h.dh_w

theorem Simple.eliminate (h : S.Simple e z) (v : E k) :
    v + S.J e z (S.dh z v) = S.along e z (ν e z v) := by
  rw [SwitchSystem.dh,map_sub,h.JH,along,w]
  abel

theorem Simple.project (h : S.Simple e z) (v : E k) :
    ⟪e z,S.dh z v⟫ = S.α e z := by
  rw [SwitchSystem.dh,inner_sub_right,kernel_orth h.skew h.ker,sub_zero]
  rfl

theorem Simple.along_norm (h : S.Simple e z) (l : ℝ) :
    ‖S.along e z l‖^2 = ‖S.w e z‖^2 + l^2 := by
  rw [along,norm_add_sq_real,real_inner_smul_right,real_inner_comm (e z),h.orth,
    norm_smul,Real.norm_eq_abs,h.unit,mul_one,sq_abs]
  ring

theorem Simple.alpha_along (_h : S.Simple e z) (l : ℝ) :
    S.L (S.α e) z (S.along e z l) = S.bRate e z + l * S.cRate e z := by
  rw [along,L_add,map_smul,smul_eq_mul]
  rfl

theorem Simple.dgap_along (h : S.Simple e z) {W : X → E k} {l : ℝ}
    (hw : W z = S.along e z l) (v : E k) :
    S.dgap W z v = S.α e z * (ν e z v - l) - ⟪S.L W z v,S.h z⟫ := by
  rw [h.toReady.dgap,hw,h.dh_along,real_inner_smul_right,real_inner_comm (e z),
    inner_sub_right,along,inner_add_right,h.orth,real_inner_smul_right,
    real_inner_self_eq_norm_sq,h.unit,one_pow,mul_one,zero_add]
  rfl

end SwitchSystem
end Fuller
