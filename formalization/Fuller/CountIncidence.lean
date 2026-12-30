module

public import Fuller.Packed
public import Fuller.Secants

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

variable {I : Type} {m d : ℕ}

/-- In the absence of a strict inequality for the truncated rank, a
secant to the incidence provides a derivation satisfying the total system. -/
theorem motion_at_top {S : Set (Lift n k r)} (h : AtMost liftCoord S d)
    (U : Ultrafilter I) (x : I → Lift n k (r+1))
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ prolong false S)
    (hr : d ≤ rk ((packed U x).low (r+1))) :
    ∃ (D : Dir (Ultra U)) (v : VecK (Ultra U) k), (packed U x).Motion (r+1) D v := by
  obtain ⟨v,hv⟩ := choose_eventually U
    (p := fun i v => secants S (truncate (x i)) (total (x i) v)) (by
      filter_upwards [hx] with i hi
      obtain ⟨v,_,he⟩ := hi.2.2
      exact ⟨v,he⟩)
  have hh : AtMost (liftCoord (n := n) (k := k) (r := r)).toContinuousLinearMap S d := h
  rw [← (truncated_reads U x).rank] at hr
  obtain ⟨D,hD⟩ := hh.lift U (fun i => truncate (x i)) (fun i => total (x i) (v i)) hr
    (by
      filter_upwards [hv] with i hi g L hg hz
      exact hi.kill hg hz)
  exact ⟨D,_,packed_motion U x v hD⟩

theorem initial_count (hk : k+2 ≤ 2*n) :
    AtMost liftCoord (initial (n := n) (k := k) false)
      (2*n + slots n k 3 - (k+1+k%2)) := by
  intro I U x hx
  obtain ⟨w,hw⟩ := packed_initial U 0 x hx
  have hl : k+1+k%2 ≤ (packed U x).deficit 3 :=
    (hw.initial hk).trans ((packed U x).through_two le_rfl)
  have he := (packed U x).deficit_eq 3
  change rk (variation (flat U x)) ≤ _
  rw [(packed_reads U x).rank]
  change rk ((packed U x).low 3) ≤ _
  omega

/-- The drop of one codimension applies equally to all ranks of the tuple.
Once the required codimension is achieved truncation suffices. -/
theorem count_step {S : Set (Lift n k r)} (hk : 1 ≤ k) (hk' : k+2 ≤ 2*n) (hr : 2 ≤ r)
    (h : AtMost liftCoord S (2*n + slots n k (r+1) - d)) (hd : d ≤ 2*n)
    (hs : ∀ X ∈ prolong false S, ∃ w, (data X).Start w) :
    AtMost liftCoord (prolong false S)
      (2*n + slots n k (r+1+1) - min (2*n) (d+1)) := by
  intro I U x hx
  let a := packed U x
  have ht : rk (variation (flat U (fun i => truncate (x i)))) ≤
      2*n + slots n k (r+1) - d := h U _ (hx.mono fun i hi => hi.2.1)
  rw [(truncated_reads U x).rank] at ht
  change rk (a.low (r+1)) ≤ _ at ht
  have he := a.deficit_eq (r+1)
  have hl : min (2*n) (d+1) ≤ a.deficit (r+1+1) := by
    rw [DataK.deficit_succ]
    by_contra! hn
    have hf : 2*n + slots n k (r+1) - d ≤ rk (a.low (r+1)) := by omega
    obtain ⟨D,v,hm⟩ := motion_at_top h U x hx hf
    obtain ⟨w,hw⟩ := choose_eventually U (p := fun i w => (data (x i)).Start w)
      (hx.mono fun i hi => hs _ hi)
    have hw' : a.Start (values U w) := start_up U (fun i => data (x i)) w hw
    have h₁ := hw'.drop hk hk' (by omega) hm (by omega)
    omega
  have hb := a.deficit_eq (r+1+1)
  change rk (variation (flat U x)) ≤ _
  rw [(packed_reads U x).rank]
  change rk (a.low (r+1+1)) ≤ _
  omega

theorem incidence_count (hk : 1 ≤ k) (hk' : k+2 ≤ 2*n) (m : ℕ) :
    AtMost liftCoord (incidence (n := n) (k := k) false m)
      (2*n + slots n k (2+m+1) - min (2*n) (k+1+k%2+m)) := by
  induction m with
  | zero =>
    rw [Nat.add_zero (k+1+k%2),min_eq_right (by omega)]
    exact initial_count hk'
  | succ m ih =>
    have hh := count_step hk hk' (Nat.le_add_right 2 m) ih (min_le_left ..)
      (fun X hx => start_incidence (m+1) (X := X) hx)
    have he : min (2*n) (min (2*n) (k+1+k%2+m)+1) = min (2*n) (k+1+k%2+(m+1)) := by
      omega
    rw [he] at hh
    exact hh

theorem final_count (hk : 1 ≤ k) (hk' : k+2 ≤ 2*n) :
    AtMost liftCoord (incidence (n := n) (k := k) false (bound n k))
      (finrank ℝ (Arrays n k (2+bound n k))) := by
  have he := incidence_count hk hk' (bound n k)
  have hb : min (2*n) (k+1+k%2+bound n k) = 2*n := by
    unfold bound
    split <;> omega
  rw [hb,Nat.add_sub_cancel_left] at he
  rw [array_slots]
  exact he

end Fuller.Algebraic
