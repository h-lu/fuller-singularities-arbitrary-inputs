module

public import Fuller.Brackets

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry
open scoped RealInnerProductSpace

variable {n k : ℕ} {H : E k →L[ℝ] E k} {e : E k}

abbrev nullity (H : E k →L[ℝ] E k) :=
  Module.finrank ℝ (LinearMap.ker H.toLinearMap)

theorem center_exists {Y : Lift n k 1} {v : E k} (hv : ‖v‖ ≤ 1) (h : goh Y v = drift Y) :
    ∃ w, center Y w := by
  let K := LinearMap.ker (goh Y).toLinearMap
  obtain ⟨y,hy,w,hw,hvw⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
  have hor := (K.mem_orthogonal w).mp hw
  have hy' : goh Y y = 0 := hy
  rw [hvw] at h hv
  rw [map_add,hy',zero_add] at h
  refine ⟨w,h,?_,fun z hz => (real_inner_comm ..).trans (hor z hz)⟩
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y w (hor y hy)
  nlinarith [sq_nonneg ‖y‖,norm_nonneg (y+w)]

theorem center_unique {Y : Lift n k 1} {w v : E k} (hw : center Y w) (hv : center Y v) : w = v := by
  have h : goh Y (w-v) = 0 := by rw [map_sub,hw.1,hv.1,sub_self]
  have hh : ⟪w-v,w-v⟫ = 0 := by rw [inner_sub_left,hw.2.2 _ h,hv.2.2 _ h,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

theorem invertible_iff_nullity : H.IsInvertible ↔ nullity H = 0 := by
  rw [nullity,Submodule.finrank_eq_zero,LinearMap.ker_eq_bot]
  refine ⟨fun hi => hi.injective,fun hi => ?_⟩
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv,rfl⟩

theorem kernel_unit (h : nullity H = 1) : ∃ e : E k, ‖e‖ = 1 ∧ H e = 0 := by
  obtain ⟨u,hn,_⟩ := finrank_eq_one_iff'.mp h
  have hu : (u : E k) ≠ 0 := fun he => hn (Subtype.ext he)
  refine ⟨NormedSpace.normalize (u : E k), NormedSpace.norm_normalize hu,?_⟩
  rw [NormedSpace.normalize,map_smul,show H u = 0 from u.property,smul_zero]

theorem kernel_line_iff (he : ‖e‖ = 1) (h : H e = 0) :
    nullity H = 1 ↔ ∀ v : E k, H v = 0 → ∃ c : ℝ, c • e = v := by
  let u : LinearMap.ker H.toLinearMap := ⟨e,h⟩
  have hn : u ≠ 0 := by
    intro hh
    have : e = 0 := congrArg Subtype.val hh
    simp [this] at he
  rw [nullity,finrank_eq_one_iff_of_ne_zero' u hn]
  constructor
  · intro hh v hv
    obtain ⟨c,hc⟩ := hh ⟨v,hv⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  · intro hh v
    obtain ⟨c,hc⟩ := hh v v.property
    exact ⟨c,Subtype.ext hc⟩

/-- Rank-one update used also to build the smooth moving kernel. -/
def augment (H : E k →L[ℝ] E k) (e : E k) : E k →L[ℝ] E k :=
  H + (innerSL ℝ e).smulRight e

theorem augment_apply (v : E k) : augment H e v = H v + ⟪e,v⟫ • e := rfl

theorem augment_smooth :
    ContDiff ℝ ∞ (fun z : (E k →L[ℝ] E k) × E k => augment z.1 z.2) := by
  let L : E k →L[ℝ] E k →L[ℝ] ℝ := innerSL ℝ
  exact contDiff_fst.add ((L.contDiff.comp contDiff_snd).smulRight contDiff_snd)

theorem augment_invertible (hH : Skew H) (hd : nullity H = 1) (he : ‖e‖ = 1) (hk : H e = 0) :
    (augment H e).IsInvertible := by
  rw [invertible_iff_nullity,nullity,Submodule.finrank_eq_zero]
  apply eq_bot_iff.mpr
  intro v hv
  have hh : H v + ⟪e,v⟫ • e = 0 := hv
  have hz := congrArg (fun w => ⟪e,w⟫) hh
  simp only [inner_add_right,real_inner_smul_right,hH e v,hk,inner_zero_right,
    real_inner_self_eq_norm_sq,he] at hz
  have hb : ⟪e,v⟫ = 0 := by linarith
  rw [hb,zero_smul,add_zero] at hh
  obtain ⟨c,rfl⟩ := (kernel_line_iff he hk).mp hd v hh
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he] at hb
  rw [show c = 0 by linarith,zero_smul]
  exact Submodule.zero_mem _

end Geometry
end Fuller
