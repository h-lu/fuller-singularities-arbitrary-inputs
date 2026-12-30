module

public import Fuller.RealStart
public import Fuller.UltraStart

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

theorem rate_truncate (X : Lift n k (r+3)) (e w v : VecK ℝ k) :
    (data (truncate X)).rate e w v = (data X).rate e w v := by
  change (data (truncate X)).velocityBracket (aff w) (inc e) (aff v) =
    (data X).velocityBracket _ _ _
  rw [DataK.velocityBracket_apply,DataK.velocityBracket_apply,truncate_F,
    truncate_J,truncate_b _ (by omega)]
  rfl

theorem start_truncate {X : Lift n k (r+1)} (hr : 2 ≤ r) {w : VecK ℝ k}
    (h : (data (truncate X)).Start w) : (data X).Start w := by
  obtain ⟨s,rfl⟩ : ∃ s, r = s+2 := ⟨r-2,by omega⟩
  have hd : (data (truncate X)).nullity = (data X).nullity := by
    rw [DataK.nullity,DataK.nullity,truncate_H]
  have hc : (data X).Center w := by
    obtain ⟨hv,ho⟩ := h.center
    rw [DataK.Compat,truncate_gamma] at hv
    rw [truncate_H] at ho
    exact ⟨hv,ho⟩
  refine ⟨h.costate,?_,hc,fun hz => h.regular (hd.trans hz),fun hz => ?_⟩
  · have hs := h.switching
    unfold DataK.Switching DataK.C at hs
    rw [truncate_F] at hs
    exact hs
  · obtain ⟨e,u,he⟩ := h.endpoint (hd.trans hz)
    exact ⟨e,u,hz,he.axis,by rw [← truncate_H X]; exact he.kernel,hc,he.onLine,
      he.sphere,by rw [← rate_truncate X]; exact he.vanishes⟩

theorem start_incidence (m : ℕ) {X : Lift n k (2+m)} (hx : X ∈ incidence false m) :
    ∃ w, (data X).Start w := by
  induction m with
  | zero => exact data_start hx
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih (X := truncate X) hx.2.1
    exact ⟨w,start_truncate (Nat.le_add_right 2 m) hw⟩

theorem start_incidence_up {I : Type} (U : Ultrafilter I) (m : ℕ)
    (x : I → Lift n k (2+m)) (hx : ∀ᶠ i in (U : Filter I), x i ∈ incidence false m) :
    ∃ w, (dataU U (fun i => data (x i))).Start w := by
  obtain ⟨w,hw⟩ := choose_eventually U (p := fun i w => (data (x i)).Start w)
    (hx.mono fun _ hi => start_incidence m hi)
  exact ⟨_,start_up U (fun i => data (x i)) w hw⟩

end Fuller.Algebraic
