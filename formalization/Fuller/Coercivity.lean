module

public import Fuller.Tip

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

def measureGap (S : SwitchSystem X k) (e : X → E k) (z : X) :=
  |S.energy e z| + S.y e z ^ 2

theorem measureGap_nonneg (S : SwitchSystem X k) (e : X → E k) (z : X) :
    0 ≤ S.measureGap e z := add_nonneg (abs_nonneg _) (sq_nonneg _)

theorem potential_abs (S : SwitchSystem X k) (e : X → E k) (z : X) :
    |S.potential e z| = |S.weight e z| * S.y e z ^ 2 := by
  rw [potential,← sq,abs_mul,abs_of_nonneg (sq_nonneg (S.y e z))]

theorem Interior.lower_gap (h : S.Interior e z) :
    S.r z ≤ (1 + |S.weight e z|) / (1 - ‖S.singular e z‖) * S.measureGap e z := by
  have ht := le_gap (S := S) (z := z) (w := S.singular e) (δ := 1-‖S.singular e z‖)
    (by rw [sub_sub_cancel])
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.singular_lt)
  rw [← mul_assoc,mul_div_cancel₀ _ (sub_pos.mpr h.singular_lt).ne']
  have hg : S.gap (S.singular e) z = S.energy e z + S.potential e z := by
    rw [energy,sub_add_cancel]
  apply ht.trans
  rw [hg,measureGap]
  have ha := le_abs_self (S.potential e z)
  rw [potential_abs] at ha
  nlinarith only [ha,le_abs_self (S.energy e z),sq_nonneg (S.y e z),
    mul_nonneg (abs_nonneg (S.energy e z)) (abs_nonneg (S.weight e z))]

theorem Interior.upper_gap (h : S.Interior e z) :
    S.y e z ^ 2 ≤ 2 / |S.weight e z| * (|S.energy e z| + S.r z) := by
  apply le_of_mul_le_mul_left _ (abs_pos.mpr h.weight_ne)
  rw [← mul_assoc,mul_div_cancel₀ _ (abs_pos.mpr h.weight_ne).ne',← potential_abs]
  have hp : S.potential e z = S.gap (S.singular e) z - S.energy e z := by
    rw [energy,sub_sub_cancel]
  have hn := le_gap (S := S) (w := S.singular e) (z := z) (δ := 0)
    (by rw [sub_zero]; exact h.singular_lt.le)
  rw [zero_mul] at hn
  rw [hp]
  apply (abs_sub ..).trans
  rw [abs_of_nonneg hn]
  linarith [gap_le (S := S) h.singular_lt.le, abs_nonneg (S.energy e z)]

theorem Interior.energy_bound (h : S.Interior e z) {A B C : ℝ}
    (hr : S.r z ≤ A * S.measureGap e z) (hb : ‖S.energyRow e z v‖ ≤ B)
    (hc : ‖S.L (S.weight e) z v‖ ≤ C) :
    |S.denergy e z v| ≤ (B * A + C) * S.measureGap e z := by
  rw [h.energy_rate]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (S.y e z)),add_mul,mul_assoc B]
  apply add_le_add
  · apply ((S.energyRow e z v).le_opNorm _).trans
    exact mul_le_mul hb hr (S.r_nonneg z) ((norm_nonneg _).trans hb)
  · exact mul_le_mul hc (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)
      ((norm_nonneg _).trans hc)

theorem Interior.edge_bound (h : S.Interior e z) {σ τ A B : ℝ}
    (hσ : |σ| = 1) (hτ : |τ| = 1) (hs : 0 ≤ τ * σ * S.y e z) (hv : ‖v‖ ≤ 1)
    (hr : S.r z ≤ A * S.measureGap e z) (hb : ‖S.edgeRow e σ z v‖ ≤ B) :
    τ * S.dcompensated e σ z v ≤ B * A * S.measureGap e z := by
  rw [mul_assoc]
  exact (h.edge_upper hσ hτ hs hv).trans (mul_le_mul hb hr (S.r_nonneg z)
    ((norm_nonneg _).trans hb))

end SwitchSystem
end Fuller
