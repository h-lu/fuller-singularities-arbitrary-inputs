module

public import Fuller.Segment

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

theorem L_inner {f g : X → E k} (S : SwitchSystem X k) (v : E k)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    S.L (fun y => ⟪f y,g y⟫) z v =
      ⟪f z,S.L g z v⟫ + ⟪S.L f z v,g z⟫ := by
  unfold L
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.inner ℝ
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem L_apply {A : X → E k →L[ℝ] ℝ} {g : X → E k} (S : SwitchSystem X k) (v : E k)
    (hA : ContDiffAt ℝ ∞ A z) (hg : ContDiffAt ℝ ∞ g z) :
    S.L (fun y => A y (g y)) z v = A z (S.L g z v) + S.L A z v (g z) := by
  unfold L
  rw [((hA.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem L_mul {f g : X → ℝ} (S : SwitchSystem X k) (v : E k)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    S.L (fun y => f y * g y) z v = f z * S.L g z v + g z * S.L f z v := by
  unfold L
  change fderiv ℝ (f*g) z _ = _
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.mul
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem L_plus {f g : X → ℝ} (S : SwitchSystem X k) (v : E k)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    S.L (fun y => f y + g y) z v = S.L f z v + S.L g z v := by
  unfold L
  change fderiv ℝ (f+g) z _ = _
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.add
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem alpha_residual {w : E k} (hs : ∀ᶠ y in 𝓝 z, S.Simple e y) (hw : S.H z w = S.a z)
    (v : E k) :
    S.L (S.α e) z v = ⟪e z,S.L (fun y => S.dh y w) z v⟫ := by
  have h := hs.self_of_nhds
  have hd : ContDiffAt ℝ ∞ (fun y => S.dh y w) z := h.da.sub (h.dH.clm_apply contDiffAt_const)
  have he : S.α e =ᶠ[𝓝 z] fun y => ⟪e y,S.dh y w⟫ :=
    hs.mono fun _ hy => (hy.project _).symm
  calc
    _ = S.L (fun y => ⟪e y,S.dh y w⟫) z v := by rw [L,he.fderiv_eq]; rfl
    _ = _ := by rw [L_inner S v h.de hd,show S.dh z w = 0 from sub_eq_zero.mpr hw.symm,
                    inner_zero_right,add_zero]

/-- The row multiplying h in the first-order correction. -/
def correction (S : SwitchSystem X k) (e : X → E k) (z : X) : E k →L[ℝ] ℝ :=
  (S.row (S.α e) z).comp (S.J e z)

def y (S : SwitchSystem X k) (e : X → E k) (z : X) : ℝ :=
  S.α e z + S.correction e z (S.h z)

theorem Simple.dcorrection (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.correction e) z :=
  (h.toReady.row_smooth h.dα).clm_comp h.dJ

theorem Simple.dy (h : S.Simple e z) : ContDiffAt ℝ ∞ (S.y e) z :=
  h.dα.add (h.dcorrection.clm_apply h.dh)

theorem Simple.Ls (h : S.Simple e z) (v : E k) :
    S.L (S.s e) z v = S.α e z + ⟪S.L e z v,S.h z⟫ := by
  unfold s
  rw [L_inner S v h.de h.dh,show S.L S.h z v = _ from h.rate v,h.project]

/-- The terms that would have contained the derivative of h cancel. -/
theorem Simple.Ly (h : S.Simple e z) (v : E k) :
    S.L (S.y e) z v = S.bRate e z + ν e z v * S.cRate e z +
      S.L (S.correction e) z v (S.h z) := by
  unfold y
  rw [L_plus S v h.dα (h.dcorrection.clm_apply h.dh),
    L_apply S v h.dcorrection h.dh,← add_assoc,
    show S.L S.h z v = _ from h.rate v,← h.alpha_along,← h.eliminate,L_add]
  rfl

theorem y_zero (hh : S.h z = 0) (ha : S.α e z = 0) : S.y e z = 0 := by
  rw [y,hh,ha,map_zero,add_zero]

end SwitchSystem
end Fuller
