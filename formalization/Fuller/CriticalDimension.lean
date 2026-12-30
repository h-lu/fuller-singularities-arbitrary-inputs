module

public import Fuller.CriticalIncidence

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

namespace Direction

def variation (b : E n) (x : Moving n k) (q : Obs k) : Moving n k :=
  let p := x.1.1.2
  let w := x.2.1
  let C : Fin (k+1) → E n := Fin.cases 0 fun i => q.2.2.2.1 i • b
  let J : Fin (k+1) → E n →L[ℝ] E n := Fin.cases 0 fun i =>
    (q.2.2.2.2 i - q.2.1 * p (x.1.2.2 i.succ w)) • p.smulRight b
  (((0,q.1 • p),C,J), (q.2.1 - q.1) • w, q.2.2.1 • p)

theorem differential_apply (b : E n) (x z : Moving n k) :
    differential b x z =
      (x.1.1.2 0 + z.1.1.2 b,
       x.1.1.2 z.2.1 + z.1.1.2 x.2.1,
       x.2.2 0 + z.2.2 b,
       fun i => x.1.1.2 (z.1.2.1 i.succ) + z.1.1.2 (x.1.2.1 i.succ),
       fun i => (x.2.2 (z.1.2.1 i.succ) + z.2.2 (x.1.2.1 i.succ)) +
        (x.1.1.2 (x.1.2.2 i.succ z.2.1 + z.1.2.2 i.succ x.2.1) + z.1.1.2 (x.1.2.2 i.succ x.2.1))) :=
  rfl

/-- Explicit right inverse. The variation of each first derivative uses
the nonzero base direction dual to the normalized covector. -/
theorem surjective {b : E n} {x : Moving n k} (hx : x ∈ movingIncidence k b) :
    Function.Surjective (differential b x) := by
  rintro q
  refine ⟨variation b x q,?_⟩
  rw [differential_apply]
  have hb := hx.1
  have hw := hx.2.1
  have hd := hx.2.2.1
  have hC := hx.2.2.2.1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp [variation, hb]
  · simp [variation, hw]
  · simp [variation, hb]
  · funext i
    simp [variation, hb, hC]
  · funext i
    simp [variation, hb, hw, hd, hC]
    ring

end Direction

theorem dim_moving (b : E n) :
    dimH (movingIncidence k b) ≤
      ((n+n + finrank ℝ (Data n k) + (n+n) - (1+(1+(1+(k+k)))) : ℕ) : ℝ≥0∞) := by
  have h₁ : finrank ℝ (Moving n k) = n+n + finrank ℝ (Data n k) + (n+n) := by
    rw [finrank_prod,finrank_prod,rank_phase]
  have h₂ : finrank ℝ (Direction.Obs k) = 1+(1+(1+(k+k))) := by
    simp [Direction.Obs,finrank_prod]
  rw [← h₁, ← h₂]
  refine dimH_le_of_local fun x hx => level_patch (Direction.derivative b x)
    (Direction.surjective hx) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Direction.eqns_at hz).trans (Direction.eqns_at hx).symm

end First
end Fuller
