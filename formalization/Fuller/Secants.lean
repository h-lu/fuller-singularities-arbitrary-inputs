module

public import Fuller.Geometry

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry

variable {n k r : ℕ} {S : Set (Lift n k r)} {x w : Lift n k r}

/-- The paratingent graph is closed even before restricting its base to S. -/
theorem secants_closed (S : Set (Lift n k r)) :
    IsClosed {p : Lift n k r × Lift n k r | secants S p.1 p.2} := by
  rw [← closure_subset_iff_isClosed]
  intro p hp ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp hp (ε/2) he
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hd
  obtain ⟨y,hy,z,hz,t,h₁,h₂,ht,h₃,hr⟩ := hq (ε/2) he
  have hb (a : Lift n k r) (ha : ‖a - q.1‖ < ε/2) : ‖a - p.1‖ < ε := by
    have h := dist_triangle a q.1 p.1
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev q.1] at h
    linarith [hd.1]
  refine ⟨y,hy,z,hz,t,hb y h₁,hb z h₂,ht,by linarith,?_⟩
  have heq : z - y - t • p.2 = z - y - t • q.2 - t • (p.2 - q.2) := by
    rw [smul_sub]
    abel
  rw [heq]
  apply (norm_sub_le ..).trans_lt
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith [mul_lt_mul_of_pos_left hd.2 ht]

theorem secants.map {s : ℕ} {T : Set (Lift n k s)} (h : secants S x w)
    (L : Lift n k r →L[ℝ] Lift n k s) (hL : MapsTo L S T) :
    secants T (L x) (L w) := by
  intro ε hε
  have hpos : 0 < ‖L‖ + 1 := by positivity
  let δ := min ε (ε / (‖L‖ + 1))
  obtain ⟨y,hy,z,hz,t,h₁,h₂,ht,h₃,hr⟩ := h δ (by unfold δ; positivity)
  have bound (a : Lift n k r) (c : ℝ) (hc : 0 < c) (ha : ‖a‖ < δ * c) :
      ‖L a‖ < ε * c := by
    have hd : δ * (‖L‖ + 1) ≤ ε := (le_div_iff₀ hpos).mp (min_le_right ..)
    calc
      ‖L a‖ ≤ ‖L‖ * ‖a‖ := L.le_opNorm _
      _ ≤ (‖L‖ + 1) * ‖a‖ := by gcongr; linarith
      _ < (‖L‖ + 1) * (δ * c) := by gcongr
      _ = δ * (‖L‖ + 1) * c := by ring
      _ ≤ ε * c := by gcongr
  refine ⟨L y,hL hy,L z,hL hz,t,?_,?_,ht,h₃.trans_le (min_le_left ..),?_⟩
  · simpa using bound (y-x) 1 one_pos (by simpa)
  · simpa using bound (z-x) 1 one_pos (by simpa)
  · simpa using bound (z-y-t • w) _ ht hr

/-- Strict differentiation is needed here because neither of the two points
of the defining secant has to be the limit. -/
theorem secants.kill {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Lift n k r → V} {L : Lift n k r →L[ℝ] V}
    (h : secants S x w) (hg : HasStrictFDerivAt g L x)
    (hz : ∀ᶠ z in 𝓝 x, z ∈ S → g z = 0) : L w = 0 := by
  by_contra hn
  let C := ‖L‖ + (1 + ‖w‖)
  have hC : 0 < C := by unfold C; positivity
  let δ := ‖L w‖ / (2*C)
  have hd : 0 < δ := div_pos (norm_pos_iff.mpr hn) (by positivity)
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hd)
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp hz
  obtain ⟨y,hy,z,hz',t,h₁,h₂,ht,_,hr⟩ := h (min (min a b) (min δ 1)) (by positivity)
  rw [lt_min_iff,lt_min_iff,lt_min_iff] at h₁ h₂
  have hgy := hb' (y := y) (by rw [dist_eq_norm]; exact h₁.1.2) hy
  have hgz := hb' (y := z) (by rw [dist_eq_norm]; exact h₂.1.2) hz'
  have hL : ‖L (z-y)‖ ≤ δ * ‖z-y‖ := by
    have hi := ha' (y := (z,y)) (by
      rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
      exact ⟨h₂.1.1,h₁.1.1⟩)
    simpa only [hgy,hgz,sub_self,zero_sub,norm_neg] using hi
  have he : ‖z-y-t • w‖ ≤ min δ 1 * |t| := hr.le.trans
    (mul_le_mul_of_nonneg_right (min_le_right ..) ht.le)
  have he' : ‖z-y‖ ≤ (1 + ‖w‖) * |t| := by
    have hi := norm_le_norm_sub_add (z-y) (t • w)
    rw [norm_smul,Real.norm_eq_abs] at hi
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right δ 1) ht.le]
  have hu : ‖L (z-y-t • w)‖ ≤ ‖L‖ * (δ * |t|) := by
    apply (L.le_opNorm _).trans
    gcongr
    exact he.trans (by gcongr; exact min_le_left ..)
  have hi := norm_le_norm_sub_add (t • L w) (L (z-y))
  rw [norm_smul,Real.norm_eq_abs,norm_sub_rev,← L.map_smul,← L.map_sub] at hi
  have heq : δ * (2 * C) = ‖L w‖ := div_mul_cancel₀ _ (by positivity)
  have hu' : ‖L w‖ ≤ C * δ := by
    apply le_of_mul_le_mul_right _ ht
    unfold C
    linarith only [hi,hu,hL,mul_le_mul_of_nonneg_left he' hd.le]
  nlinarith [norm_pos_iff.mpr hn]

end Geometry
end Fuller
