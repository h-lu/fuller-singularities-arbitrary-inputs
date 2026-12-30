module

public import Fuller.FirstJet

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

open Module
open scoped ENNReal

namespace First
variable {n k : ℕ}

abbrev Base (n k : ℕ) := Phase n × Data n k
abbrev Moving (n k : ℕ) := Base n k × Phase n

/-- An additional value equation is available if the drift is annihilated. -/
def baseIncidence (k : ℕ) (b : E n) : Set (Base n k) :=
  {x | x.1.2 b = 1 ∧ ∀ i, x.1.2 (x.2.1 i) = 0}

/-- A nonzero moving direction in the projectivized tangent of the zero
locus. Its base velocity is normalized by the covector. The vertical
direction is taken modulo the radial direction. -/
def movingIncidence (k : ℕ) (b : E n) : Set (Moving n k) :=
  {x | x.1.1.2 b = 1 ∧ x.1.1.2 x.2.1 = 1 ∧ x.2.2 b = 0 ∧
    (∀ i : Fin k, x.1.1.2 (x.1.2.1 i.succ) = 0) ∧
    ∀ i : Fin k, x.2.2 (x.1.2.1 i.succ) + x.1.1.2 (x.1.2.2 i.succ x.2.1) = 0}

theorem rank_phase (n : ℕ) : finrank ℝ (Phase n) = n+n := by
  rw [finrank_prod, finrank_cotangent, finrank_euclideanSpace_fin]

theorem rank_data_pos (hn : 1 ≤ n) (k : ℕ) : 0 < finrank ℝ (Data n k) := by
  rw [finrank_prod, finrank_columns]
  have h : 0 < (k + 1) * n := Nat.mul_pos (by omega) hn
  omega

theorem dim_base (b : E n) :
    dimH (baseIncidence k b) ≤
      ((n+n + finrank ℝ (Data n k) - (1 + (k+1)) : ℕ) : ℝ≥0∞) := by
  have h₁ : finrank ℝ (Base n k) = n+n + finrank ℝ (Data n k) := by
    rw [finrank_prod, rank_phase]
  have h₂ : finrank ℝ (ℝ × (Fin (k+1) → ℝ)) = 1 + (k+1) := by simp [finrank_prod]
  rw [← h₁, ← h₂]
  refine dimH_le_of_local fun x hx => ?_
  let dp : Base n k →L[ℝ] (E n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let dc (i : Fin (k+1)) : Base n k →L[ℝ] E n :=
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have h₀ := (dp.hasStrictFDerivAt (x := x)).clm_apply (hasStrictFDerivAt_const b x)
  let A (i : Fin (k+1)) := (dp x).comp (dc i) + dp.flip (dc i x)
  have hA : HasStrictFDerivAt (fun y i => dp y (dc i y)) (ContinuousLinearMap.pi A) x :=
    hasStrictFDerivAt_pi.mpr fun i => dp.hasStrictFDerivAt.clm_apply (dc i).hasStrictFDerivAt
  refine level_patch (h₀.prodMk hA) ?_ ?_
  · rintro ⟨r,v⟩
    refine ⟨((0,r • x.1.2),(fun i => v i • b,0)), ?_⟩
    apply Prod.ext
    · change x.1.2 0 + (r • x.1.2) b = r
      simp [hx.1]
    · funext i
      change x.1.2 (v i • b) + (r • x.1.2) (x.2.1 i) = v i
      simp [hx.1, hx.2 i]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact Prod.ext (hz.1.trans hx.1.symm) (funext fun i => (hz.2 i).trans (hx.2 i).symm)

namespace Direction

abbrev Obs (k : ℕ) := ℝ × ℝ × ℝ × (Fin k → ℝ) × (Fin k → ℝ)

def eqns (b : E n) (x : Moving n k) : Obs k :=
  (x.1.1.2 b, x.1.1.2 x.2.1, x.2.2 b,
    fun i => x.1.1.2 (x.1.2.1 i.succ),
    fun i => x.2.2 (x.1.2.1 i.succ) + x.1.1.2 (x.1.2.2 i.succ x.2.1))

theorem eqns_at {b : E n} {x : Moving n k} (h : x ∈ movingIncidence k b) :
    eqns b x = (1, 1, 0, 0, 0) :=
  Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1
    (Prod.ext (funext h.2.2.2.1) (funext h.2.2.2.2))))

def dp : Moving n k →L[ℝ] (E n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

def dw : Moving n k →L[ℝ] E n :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def dd : Moving n k →L[ℝ] (E n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def dc (i : Fin k) : Moving n k →L[ℝ] E n :=
  (ContinuousLinearMap.proj i.succ).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))

def dj (i : Fin k) : Moving n k →L[ℝ] (E n →L[ℝ] E n) :=
  (ContinuousLinearMap.proj i.succ).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))

def differential (b : E n) (x : Moving n k) : Moving n k →L[ℝ] Obs k :=
  ((dp x).comp (0 : Moving n k →L[ℝ] E n) + dp.flip b).prod <|
  ((dp x).comp dw + dp.flip (dw x)).prod <|
  ((dd x).comp (0 : Moving n k →L[ℝ] E n) + dd.flip b).prod <|
  (ContinuousLinearMap.pi (fun i : Fin k => (dp x).comp (dc i) + dp.flip (dc i x))).prod
    (ContinuousLinearMap.pi fun i : Fin k =>
      ((dd x).comp (dc i) + dd.flip (dc i x)) +
      ((dp x).comp ((dj i x).comp dw + (dj i).flip (dw x)) + dp.flip (dj i x (dw x))))

theorem derivative (b : E n) (x : Moving n k) :
    HasStrictFDerivAt (eqns b) (differential b x) x := by
  have hp := (dp (n := n) (k := k)).hasStrictFDerivAt (x := x)
  have hw := (dw (n := n) (k := k)).hasStrictFDerivAt (x := x)
  have hD := (dd (n := n) (k := k)).hasStrictFDerivAt (x := x)
  have hb := hasStrictFDerivAt_const (𝕜 := ℝ) b x
  unfold eqns differential
  refine (hp.clm_apply hb).prodMk ((hp.clm_apply hw).prodMk ((hD.clm_apply hb).prodMk
    (HasStrictFDerivAt.prodMk (hasStrictFDerivAt_pi.mpr ?_) (hasStrictFDerivAt_pi.mpr ?_))))
  · exact fun i => hp.clm_apply (dc i).hasStrictFDerivAt
  · exact fun i => (hD.clm_apply (dc i).hasStrictFDerivAt).add
      (hp.clm_apply ((dj i).hasStrictFDerivAt.clm_apply hw))

end Direction
end First
end Fuller
