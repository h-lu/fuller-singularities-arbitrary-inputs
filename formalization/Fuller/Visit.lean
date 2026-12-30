module

public import Fuller.JetVelocity

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Geometry

variable {n k r : ℕ} {D : Set ℝ} {t : ℝ} {S : Set (Lift n k r)}

theorem secants_of_returns {γ : ℝ → Lift n k r} {w : Lift n k r}
    {ℒ : Filter ℝ} [ℒ.NeBot] (hℒ : ℒ ≤ 𝓝[D \ {t}] t)
    (hd : HasDerivAtFilter γ w (ℒ ×ˢ pure t))
    (h : γ t ∈ S) (hh : ∀ᶠ b in ℒ, γ b ∈ S) : secants S (γ t) w := by
  intro ε hε
  have hγ := hd.hasFDerivAtFilter.tendsto_nhds (hℒ.trans nhdsWithin_le_nhds)
  have ht : Tendsto (fun b => b) ℒ (𝓝 t) := tendsto_id.mono_left (hℒ.trans nhdsWithin_le_nhds)
  have hn : ∀ᶠ b in ℒ, b ∈ D \ {t} := hℒ self_mem_nhdsWithin
  obtain ⟨b, hb, ⟨_,hne⟩, he, ht', hs⟩ := (hh.and (hn.and
    ((Metric.tendsto_nhds.mp hγ ε hε).and ((Metric.tendsto_nhds.mp ht ε hε).and
      (Metric.tendsto_nhds.mp (slope_limit hℒ hd) ε hε))))).exists
  have hpos := abs_pos.mpr (sub_ne_zero.mpr (show b ≠ t from hne))
  refine ⟨γ t,h,γ b,hb,b-t, by simpa using hε, by simpa [dist_eq_norm] using he,
    hpos, by simpa [Real.dist_eq] using ht', ?_⟩
  have hs' := mul_lt_mul_of_pos_left hs hpos
  rw [dist_eq_norm, slope_def_module, ← Real.norm_eq_abs, ← norm_smul, smul_sub,
    smul_inv_smul₀ (sub_ne_zero.mpr (show b ≠ t from hne)), Real.norm_eq_abs, mul_comm] at hs'
  exact hs'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] {f : Fields n k M} {T : ℝ} {q : ℝ → M}
  {p : Costate n q} {u : ℝ → E k} {a : M}

theorem lifted_eval (f : Fields n k M) (a : M) (p : Costate n q) (r : ℕ) :
    liftedJet r f a p = evalLift r f a ∘ phase a p := rfl

theorem composed_return {ℒ : Filter ℝ} {v : E k}
    (hle : ℒ ≤ 𝓝 t) (ha : q t ∈ (chartAt (E n) a).source)
    (hd : HasDerivAtFilter (phase a p) (flowRhs f a v (phase a p t)) (ℒ ×ˢ pure t)) (r : ℕ) :
    HasDerivAtFilter (liftedJet r f a p) (total (liftedJet (r+1) f a p t) v) (ℒ ×ˢ pure t) := by
  have hx : (phase a p t).1 ∈ (chartAt (E n) a).target := (chartAt (E n) a).map_source ha
  have hg := ((eval_smooth f hx r).differentiableAt (by simp)).hasFDerivAt
  rw [lifted_eval, lifted_eval, Function.comp_apply, ← total_eq f hx]
  exact compose_direction hle hd hg

/-- Lemma 3.2, applied in a chart containing the limiting state. The visit
hypothesis is only used at times of D for which this chart is valid. -/
theorem visit {frames : Bool} (hf : frames = true →
    ∀ x : M, LinearIndependent ℝ (fun i => f i x))
    (he : Extremal f T q p u) (hT : 0 < T) (hD : D ⊆ Icc 0 T)
    (hvis : ∀ x ∈ D, q x ∈ (chartAt (E n) a).source → liftedJet r f a p x ∈ S)
    (ht : t ∈ relDerivedSet D) (ha : q t ∈ (chartAt (E n) a).source) :
    liftedJet (r+1) f a p t ∈ prolong frames S := by
  obtain ⟨v,ℒ,hv,hl,hℒ,_,hd⟩ := he.return_phase hT hD ht.2 ht.1 ha
  have hdir := composed_return (hℒ.trans nhdsWithin_le_nhds) ha hd r
  change allowed frames _ ∧ truncate _ ∈ S ∧ ∃ v : E k, ‖v‖ ≤ 1 ∧ secants S (truncate _) (total _ v)
  rw [truncate_actual]
  refine ⟨allowed_actual frames hf he (hD ht.2) ha _, hvis t ht.2 ha, v, hv, ?_⟩
  apply secants_of_returns hℒ hdir (hvis t ht.2 ha)
  have hle : ℒ ≤ 𝓝[Icc 0 T] t := hℒ.trans (nhdsWithin_mono t (sdiff_subset.trans hD))
  filter_upwards [hℒ self_mem_nhdsWithin, hle ((he.1.2.1 t (hD ht.2)).preimage_mem_nhdsWithin
    ((chartAt (E n) a).open_source.mem_nhds ha))] with b hb hba
  exact hvis b hb.1 hba

/-- Iterate visits above the initial locus, at precisely one extra jet
order per derived operation. -/
theorem visit_incidence {frames : Bool} (hf : frames = true →
    ∀ x : M, LinearIndependent ℝ (fun i => f i x))
    (he : Extremal f T q p u) (hT : 0 < T)
    (hfirst : ∀ x ∈ derived (sigmaU T u) 1, q x ∈ (chartAt (E n) a).source →
      liftedJet 2 f a p x ∈ initial frames)
    (m : ℕ) (ht : t ∈ derived (sigmaU T u) (m+1)) (ha : q t ∈ (chartAt (E n) a).source) :
    liftedJet (2+m) f a p t ∈ incidence frames m := by
  induction m generalizing t with
  | zero => exact hfirst t ht ha
  | succ m ih =>
    rw [derived_succ] at ht
    exact visit hf he hT ((derived_subset _ _).trans (show sigmaU T u ⊆ Icc 0 T from
      fun _ h => h.1)) (fun _ hx ha => ih hx ha) ht ha

end Geometry
end Fuller
