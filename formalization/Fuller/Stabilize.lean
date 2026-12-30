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

/-- Eventual equality on a neighborhood of each point, with the threshold
allowed to depend on that point. -/
def Stabilizes (F : ℕ → Vec n M) (g : Vec n M) : Prop :=
  ∀ x : M, ∀ᶠ j : ℕ in atTop, ∀ᶠ y in 𝓝 x, F j y = g y

theorem exists_stabilizing_limit (F : ℕ → Vec n M)
    (hl : LocallyFinite fun j => {x | F (j + 1) x ≠ F j x}) :
    ∃ g, Stabilizes F g := by
  obtain ⟨g,hg⟩ := LocallyFinite.exists_forall_eventually_atTop_eventually_eq'
    (f := fun j x => F j x) hl
  have hc : ContMDiff 𝓘(ℝ, E n) (𝓘(ℝ, E n).prod 𝓘(ℝ, E n)) ∞
      (fun x => TotalSpace.mk' (E n) x (g x)) := by
    intro x
    obtain ⟨j,hj⟩ := (hg x).exists
    apply ((F j).contMDiff x).congr_of_eventuallyEq
    filter_upwards [hj] with y hy
    exact congrArg (TotalSpace.mk' (E n) y) hy.symm
  exact ⟨⟨g,hc⟩,hg⟩

def Stable (B : Set (Vec n M)) : Prop :=
  ∀ F g, Stabilizes F g → (∀ᶠ j in atTop, F j ∈ B) → g ∈ B

theorem stable_tube {B : Set (Vec n M)} (hB : IsTube B) : Stable B := by
  obtain ⟨f,r,K,a,ε,_,hK,rfl⟩ := hB
  rw [← tube_eq r a K ε f (fun i => (hK i).2.2)]
  intro F g hs hf i x hx
  obtain ⟨j,hj,he⟩ := (hf.and (hs x)).exists
  rw [← slot_congr ((hK i).2.1 hx) he r]
  exact hj i x hx

theorem stable_nhds {B : Set (Vec n M)} (ho : IsOpen B) (f : Vec n M) (hf : f ∈ B) :
    ∃ V : Set (Vec n M), IsOpen V ∧ f ∈ V ∧ V ⊆ B ∧ Stable V := by
  change TopologicalSpace.GenerateOpen {C | IsTube (n := n) (M := M) C} B at ho
  induction ho with
  | basic S hS =>
    exact ⟨S, TopologicalSpace.isOpen_generateFrom_of_mem hS, hf, subset_rfl, stable_tube hS⟩
  | univ => exact ⟨univ,isOpen_univ,hf,subset_rfl,fun _ _ _ _ => trivial⟩
  | inter U V _ _ ih₁ ih₂ =>
    obtain ⟨A,ha,hfA,hA,hsa⟩ := ih₁ hf.1
    obtain ⟨D,hd,hfD,hD,hsd⟩ := ih₂ hf.2
    refine ⟨A ∩ D,ha.inter hd,⟨hfA,hfD⟩,inter_subset_inter hA hD,?_⟩
    exact fun F g hs hu => ⟨hsa F g hs (hu.mono fun _ h => h.1), hsd F g hs (hu.mono fun _ h => h.2)⟩
  | sUnion S _ ih =>
    obtain ⟨U,hU,hfU⟩ := hf
    obtain ⟨A,ha,hfA,hA,hsa⟩ := ih U hU hfU
    exact ⟨A,ha,hfA,hA.trans (subset_sUnion_of_mem hU),hsa⟩

theorem stable_product_nhds {B : Set (Fields n k M)} (ho : IsOpen B) (f : Fields n k M)
    (hf : f ∈ B) :
    ∃ V : Set (Fields n k M), IsOpen V ∧ f ∈ V ∧ V ⊆ B ∧
      ∀ F : ℕ → Fields n k M, ∀ g : Fields n k M,
        (∀ i, Stabilizes (fun j => F j i) (g i)) → (∀ j, F j ∈ V) → g ∈ V := by
  obtain ⟨U,hu,hsub⟩ := isOpen_pi_iff'.mp ho f hf
  choose W hw hfw hwu hs using fun i => stable_nhds (hu i).1 (f i) (hu i).2
  refine ⟨univ.pi W, isOpen_set_pi (finite_univ) (fun i _ => hw i), fun i _ => hfw i,
    ?_, ?_⟩
  · exact fun g hg => hsub fun i hi => hwu i (hg i hi)
  · intro F g h hF i hi
    exact hs i _ _ (h i) (Eventually.of_forall fun j => hF j i hi)

end Whitney
end Fuller
