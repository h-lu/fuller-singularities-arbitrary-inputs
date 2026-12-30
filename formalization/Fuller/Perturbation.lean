module

public import Fuller.WhitneyTube

@[expose] public section
noncomputable section
open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff NNReal Topology

namespace Fuller

set_option autoImplicit false

namespace Whitney

attribute [local instance] whitney

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A compact support meets finitely many pieces of any given tube. -/
theorem continuous_perturb_slot [T2Space M] (f : Vec n M) (L : P →ₗ[ℝ] Vec n M)
    {S : Set M} (hS : IsCompact S) (hs : ∀ v, ∀ x ∉ S, L v x = 0) :
    Continuous (fun v => f + L v) := by
  rw [whitney, continuous_generateFrom_iff]
  rintro _ ⟨g,r,K,a,ε,hl,hk,rfl⟩
  rw [← tube_eq r a K ε g (fun i => (hk i).2.2)]
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  change ∀ i, ∀ x ∈ K i, dist (slot r (a i) (f + L u) x) (slot r (a i) g x) < ε i at hu
  have hv : ∀ᶠ v in 𝓝 u, ∀ i ∈ {j | (K j ∩ S).Nonempty}, ∀ x ∈ K i,
      dist (slot r (a i) (f + L v) x) (slot r (a i) g x) < ε i := by
    apply (eventually_all_finite (hl.finite_nonempty_inter_compact hS)).mpr
    intro i _
    apply (hk i).1.eventually_forall_of_forall_eventually
    intro x hx
    have ha := (hk i).2.1 hx
    have hc := (continuous_slot_perturb r f L ha u).dist
      ((slot_continuous r g ha).comp (continuousAt_snd (p := (u,x))))
    exact hc.eventually (gt_mem_nhds (hu i x hx))
  filter_upwards [hv] with v h i x hx
  by_cases hi : (K i ∩ S).Nonempty
  · exact h i hi x hx
  · have hxs : x ∉ S := fun h => hi ⟨x,hx,h⟩
    have ha := (hk i).2.1 hx
    have he : ∀ᶠ y in 𝓝 x, (f + L v) y = (f + L u) y := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hxs] with y hy
      simp [hs u y hy, hs v y hy]
    change dist (slot r (a i) (f + L v) x) (slot r (a i) g x) < ε i
    rw [slot_congr ha he]
    exact hu i x hx

/-- All slots may be perturbed together by the same finite-dimensional parameter. -/
theorem continuous_perturb [T2Space M] (f : Fields n k M) (L : P →ₗ[ℝ] Fields n k M)
    {S : Set M} (hS : IsCompact S) (hs : ∀ v i, ∀ x ∉ S, L v i x = 0) :
    Continuous (fun v => f + L v) := by
  refine continuous_pi fun i => ?_
  exact continuous_perturb_slot (f i) ((LinearMap.proj i).comp L) hS (fun v => hs v i)

end Whitney

end Fuller
