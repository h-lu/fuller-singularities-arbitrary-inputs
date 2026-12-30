module

public import Fuller.Stabilize
public import Fuller.Perturbation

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

def onCore (B : CoreBox n M) (r : ℕ)
    (U : Set (E n × (Fin (k + 1) → Slot n r))) : Set (Fields n k M) :=
  {f | ∀ x ∈ B.core, (chartAt (E n) B.center x, jets r B.center f x) ∈ U}

def CanPerturb (B : CoreBox n M) (r : ℕ)
    (U : Set (E n × (Fin (k + 1) → Slot n r))) : Prop :=
  ∀ (W : Set (Fields n k M)), IsOpen W → ∀ f ∈ W,
    ∃ g ∈ W, g ∈ onCore B r U ∧ ∀ i, ∀ x ∉ tsupport B.cutoff, g i x = f i x

theorem step_of_dense_parameters [T2Space M] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {B : CoreBox n M} {r : ℕ}
    {U : Set (E n × (Fin (k + 1) → Slot n r))}
    (L : P →ₗ[ℝ] Fields n k M) (hs : ∀ v i, ∀ x ∉ tsupport B.cutoff, L v i x = 0)
    (hd : ∀ f, Dense {v : P | f + L v ∈ onCore B r U}) : CanPerturb B r U := by
  intro W hW f hf
  have hc := continuous_perturb f L B.supported hs
  have hz : (0 : P) ∈ (fun v => f + L v) ⁻¹' W := by simpa using hf
  obtain ⟨v,hv,hw⟩ := (hd f).exists_mem_open (hW.preimage hc) ⟨0,hz⟩
  exact ⟨_, hw, hv, fun i x hx => by simp [hs v i x hx]⟩

theorem dense_all_cores (C : ℕ → CoreBox n M) (hl : LocallyFinite fun i => tsupport (C i).cutoff)
    (r : ℕ) (U : ℕ → Set (E n × (Fin (k + 1) → Slot n r))) (ho : ∀ i, IsOpen (U i))
    (hstep : ∀ i, CanPerturb (C i) r (U i)) :
    Dense {g : Fields n k M | ∀ i, g ∈ onCore (C i) r (U i)} := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨f,hf⟩
  obtain ⟨V,hV,hfV,hsub,hs⟩ := stable_product_nhds hW f hf
  let A := fun i => onCore (C i) r (U i)
  let H := fun j : ℕ => V ∩ ⋂ i ∈ Iio j, A i
  have hH (j) : IsOpen (H j) := hV.inter ((finite_Iio j).isOpen_biInter fun i _ =>
    open_on_core r (C i) (ho i))
  have start : f ∈ H 0 := ⟨hfV, mem_iInter₂.mpr fun i hi => (Nat.not_lt_zero i hi).elim⟩
  have step (j : ℕ) (w : H j) :
      ∃ z : H (j + 1), ∀ i, ∀ x ∉ tsupport (C j).cutoff, z.val i x = w.val i x := by
    obtain ⟨g,hg,ha,he⟩ := hstep j _ (hH j) _ w.property
    refine ⟨⟨g,hg.1,mem_iInter₂.mpr ?_⟩,he⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with h | h
    · exact h.symm ▸ ha
    · exact mem_iInter₂.mp hg.2 i h
  choose nextStage hn using step
  let F := fun j => (Nat.rec (motive := fun i => H i) ⟨f,start⟩ nextStage j).val
  have hF (j) : F j ∈ H j :=
    (Nat.rec (motive := fun i => H i) ⟨f,start⟩ nextStage j).property
  have hlf (i : Fin (k+1)) : LocallyFinite fun j => {x | F (j+1) i x ≠ F j i x} := by
    refine hl.subset fun j x hx => ?_
    by_contra h
    exact hx (hn j (Nat.rec (motive := fun l => H l) ⟨f,start⟩ nextStage j) i x h)
  choose g hg using fun i => exists_stabilizing_limit (fun j => F j i) (hlf i)
  refine ⟨g,hsub (hs F g hg (fun j => (hF j).1)),?_⟩
  intro i x hx
  have hloc : ∀ᶠ j in atTop, ∀ m, ∀ᶠ y in 𝓝 x, F j m y = g m y :=
    eventually_all.mpr fun m => hg m x
  obtain ⟨j,hj,he⟩ := ((eventually_gt_atTop i).and hloc).exists
  have heq : jets r (C i).center (F j) x = jets r (C i).center g x :=
    funext fun m => slot_congr ((C i).chart hx) (he m) r
  rw [← heq]
  exact mem_iInter₂.mp (hF j).2 i hj x hx

theorem open_dense_all_cores (C : ℕ → CoreBox n M)
    (hl : LocallyFinite fun i => tsupport (C i).cutoff)
    (r : ℕ) (U : ℕ → Set (E n × (Fin (k + 1) → Slot n r))) (ho : ∀ i, IsOpen (U i))
    (hstep : ∀ i, CanPerturb (C i) r (U i)) :
    let G := {g : Fields n k M | ∀ i, g ∈ onCore (C i) r (U i)}
    IsOpen G ∧ Dense G :=
  ⟨open_section r (fun i => (C i).center) (hl.subset fun i => (C i).core_subset)
    (fun i => (C i).compact) (fun i => (C i).chart) U ho,
    dense_all_cores C hl r U ho hstep⟩

end Whitney
end Fuller
