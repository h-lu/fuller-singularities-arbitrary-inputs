module

public import Fuller.Axis

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
open scoped RealInnerProductSpace

variable {n k : ℕ} {H : E k →L[ℝ] E k} {e : E k}

def pseudo (H : E k →L[ℝ] E k) (e : E k) : E k →L[ℝ] E k :=
  (augment H e).inverse - (innerSL ℝ e).smulRight e

theorem pseudo_smooth (hi : (augment H e).IsInvertible) :
    ContDiffAt ℝ ∞ (fun z : (E k →L[ℝ] E k) × E k => pseudo z.1 z.2) (H,e) := by
  let L : E k →L[ℝ] E k →L[ℝ] ℝ := innerSL ℝ
  exact (hi.contDiffAt_map_inverse.comp (H,e) augment_smooth.contDiffAt).sub
    (((L.contDiff.comp contDiff_snd).smulRight contDiff_snd).contDiffAt)

theorem kernel_orth (hs : Skew H) (hk : H e = 0) (v : E k) : ⟪e,H v⟫ = 0 := by
  rw [hs,hk,inner_zero_right,neg_zero]

theorem pseudo_spec (hs : Skew H) (hd : nullity H = 1) (he : ‖e‖ = 1) (hk : H e = 0)
    (v : E k) : H (pseudo H e v) = v - ⟪e,v⟫ • e ∧ ⟪e,pseudo H e v⟫ = 0 ∧
      pseudo H e (H v) = v - ⟪e,v⟫ • e := by
  have hi := augment_invertible hs hd he hk
  let y := (augment H e).inverse v
  have ha : H y + ⟪e,y⟫ • e = v := hi.self_apply_inverse v
  have hh := congrArg (fun z => ⟪e,z⟫) ha
  simp only [inner_add_right,kernel_orth hs hk,zero_add,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,one_pow,mul_one] at hh
  rw [hh] at ha
  change H (y - ⟪e,v⟫ • e) = _ ∧ ⟪e, y - ⟪e,v⟫ • e⟫ = 0 ∧
    (augment H e).inverse (H v) - ⟪e,H v⟫ • e = _
  refine ⟨?_,?_,?_⟩
  · rw [map_sub,map_smul,hk,smul_zero,sub_zero]
    exact eq_sub_of_add_eq ha
  · rw [inner_sub_right,hh,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,
      mul_one,sub_self]
  · rw [kernel_orth hs hk,zero_smul,sub_zero]
    apply hi.injective
    rw [hi.self_apply_inverse,map_sub,map_smul,augment_apply,augment_apply,
      hk,zero_add,real_inner_self_eq_norm_sq,he,one_pow,one_smul,add_sub_cancel_right]

theorem pseudo_center {Y : Lift n k 1} (hd : nullity (goh Y) = 1) (he : ‖e‖ = 1)
    (hk : goh Y e = 0) {w : E k} (hw : center Y w) :
    pseudo (goh Y) e (drift Y) = w := by
  rw [← hw.1,(pseudo_spec (goh_skew Y) hd he hk w).2.2,
    real_inner_comm w e,hw.2.2 _ hk,zero_smul,sub_zero]

end Geometry
end Fuller
