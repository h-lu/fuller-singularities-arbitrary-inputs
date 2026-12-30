module

public import Fuller.WhitneyJet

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

def tube (r : ℕ) (a : ℕ → M) (K : ℕ → Set M) (ε : ℕ → ℝ) (f : Vec n M) : Set (Vec n M) :=
  {g | ∀ i, ∀ x ∈ K i, dist (slot r (a i) g x) (slot r (a i) f x) < ε i}

theorem tube_eq (r : ℕ) (a : ℕ → M) (K : ℕ → Set M) (ε : ℕ → ℝ) (f : Vec n M)
    (he : ∀ i, 0 < ε i) :
    tube r a K ε f = {g | ∀ i, ∀ x ∈ K i, ∀ j : ℕ, j ≤ r →
      ‖iteratedFDeriv ℝ j (localField (a i) g) (chartAt (E n) (a i) x) -
       iteratedFDeriv ℝ j (localField (a i) f) (chartAt (E n) (a i) x)‖ < ε i} := by
  ext g
  exact forall_congr' fun i => forall_congr' fun x => forall_congr' fun _ =>
    slot_dist_lt (he i)

theorem open_tube (r : ℕ) (a : ℕ → M) {K : ℕ → Set M} {ε : ℕ → ℝ} (f : Vec n M)
    (hl : LocallyFinite K) (hc : ∀ i, IsCompact (K i))
    (ha : ∀ i, K i ⊆ (chartAt (E n) (a i)).source) (he : ∀ i, 0 < ε i) :
    IsOpen (tube r a K ε f) := by
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    (show IsTube (tube r a K ε f) from
      ⟨f,r,K,a,ε,hl,fun i => ⟨hc i,ha i,he i⟩,tube_eq r a K ε f he⟩)

theorem jets_eventually (r : ℕ) (a : ℕ → M) {K : ℕ → Set M} {ε : ℕ → ℝ}
    (f : Fields n k M) (hl : LocallyFinite K) (hc : ∀ i, IsCompact (K i))
    (ha : ∀ i, K i ⊆ (chartAt (E n) (a i)).source) (he : ∀ i, 0 < ε i) :
    ∀ᶠ g in 𝓝 f, ∀ i, ∀ x ∈ K i, dist (jets r (a i) g x) (jets r (a i) f x) < ε i := by
  have h : ∀ᶠ g in 𝓝 f, ∀ j, g j ∈ tube r a K ε (f j) := by
    refine eventually_all.mpr fun j => ?_
    apply (continuous_apply j).continuousAt.preimage_mem_nhds
    exact (open_tube r a (f j) hl hc ha he).mem_nhds fun i x _ => by simpa using he i
  filter_upwards [h] with g hg
  exact fun i x hx => (dist_pi_lt_iff (he i)).mpr fun j => hg j i x hx

/-- One fixed finite order across all boxes. The allowed open subsets of
coordinate jets may vary between boxes. -/
theorem open_section (r : ℕ) (a : ℕ → M) {K : ℕ → Set M}
    (hl : LocallyFinite K) (hc : ∀ i, IsCompact (K i))
    (ha : ∀ i, K i ⊆ (chartAt (E n) (a i)).source)
    (U : ℕ → Set (E n × (Fin (k + 1) → Slot n r))) (ho : ∀ i, IsOpen (U i)) :
    IsOpen {f : Fields n k M | ∀ i, ∀ x ∈ K i, (chartAt (E n) (a i) x, jets r (a i) f x) ∈ U i} := by
  refine isOpen_iff_mem_nhds.mpr fun f hf => ?_
  let F := fun i (x : M) => (chartAt (E n) (a i) x, jets r (a i) f x)
  have h (i) : IsCompact (F i '' K i) := (hc i).image_of_continuousOn fun x hx =>
    (((chartAt (E n) (a i)).continuousAt (ha i hx)).prodMk
      (jets_continuous r f (ha i hx))).continuousWithinAt
  choose ε he hs using fun i => (h i).exists_thickening_subset_open (ho i) (image_subset_iff.mpr (hf i))
  filter_upwards [jets_eventually r a f hl hc ha he] with g hg i x hx
  refine hs i (Metric.mem_thickening_iff.mpr ⟨F i x, mem_image_of_mem _ hx, ?_⟩)
  simpa only [F, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hg i x hx

theorem open_on_core (r : ℕ) (B : CoreBox n M)
    {U : Set (E n × (Fin (k + 1) → Slot n r))} (ho : IsOpen U) :
    IsOpen {f : Fields n k M | ∀ x ∈ B.core,
      (chartAt (E n) B.center x, jets r B.center f x) ∈ U} := by
  let K : ℕ → Set M := fun i => if i = 0 then B.core else ∅
  have hK : LocallyFinite K := by
    intro x
    refine ⟨univ, univ_mem, (finite_singleton (0 : ℕ)).subset ?_⟩
    intro i hi
    by_contra h
    simp [K, show i ≠ 0 from h] at hi
  have hc (i) : IsCompact (K i) := by
    by_cases h : i = 0 <;> simp [K, h, B.compact]
  have ha (i) : K i ⊆ (chartAt (E n) B.center).source := by
    by_cases h : i = 0 <;> simp [K, h, B.chart]
  have hh := open_section r (fun _ => B.center) hK hc ha (fun _ => U) (fun _ => ho)
  convert hh using 1
  ext f
  simp only [mem_ofPred_eq, K]
  constructor
  · intro h i x hx
    split at hx
    · exact h x hx
    · exact hx.elim
  · exact fun h x hx => h 0 x (by simpa using hx)

end Whitney

end Fuller
