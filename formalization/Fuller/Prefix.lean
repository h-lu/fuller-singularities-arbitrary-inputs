module

public import Fuller.Loss
public import Fuller.Coordinates
public import Fuller.Contraction

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] [Algebra ℝ K] {n k r s : ℕ}

structure DataK (K : Type) (n k : ℕ) where
  q : VecK K n
  p : VecK K n
  b : ∀ r, Block K n k r

/-- Orders strictly below s. -/
abbrev Prefix (K : Type) (n k s : ℕ) :=
  (VecK K n × VecK K n) × ((j : Fin s) → Block K n k j.val)

def slots (n k s : ℕ) :=
  ∑ j ∈ Finset.range s, (k+1) * (Fintype.card (Sym (Fin n) j) * n)

omit [Algebra ℝ K] in
theorem finrank_block (K : Type) [Field K] (n k r : ℕ) :
    finrank K (Block K n k r) = (k+1) * (Fintype.card (Sym (Fin n) r) * n) := by
  simp [Block,VecK,finrank_pi_fintype]

theorem slots_succ (K : Type) [Field K] (n k s : ℕ) :
    slots n k (s+1) = slots n k s + finrank K (Block K n k s) := by
  rw [slots,slots,Finset.sum_range_succ,finrank_block]

theorem finrank_prefix (K : Type) [Field K] (n k s : ℕ) :
    finrank K (Prefix K n k s) = 2*n + slots n k s := by
  rw [finrank_prod,finrank_prod,finrank_pi,Fintype.card_fin,
    finrank_pi_fintype,two_mul]
  simp_rw [finrank_block]
  rw [Fin.sum_univ_eq_sum_range (fun j => (k+1) * (Fintype.card (Sym (Fin n) j) * n))]
  rfl

def dBlock (B : Block K n k r) : Dir K →ₗ[K] Block K n k r where
  toFun Z i J l := Z (B i J l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dBlock_zero {B : Block K n k r} {Z : Dir K} :
    dBlock B Z = 0 ↔ ∀ i J l, Z (B i J l) = 0 := by
  simp only [funext_iff,Pi.zero_apply]
  rfl

namespace DataK
variable (a : DataK K n k)

def low (s : ℕ) : Dir K →ₗ[K] Prefix K n k s where
  toFun Z := ((variation a.q Z,variation a.p Z), fun j => dBlock (a.b j.val) Z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def missing (s : ℕ) := loss (a.low s) (dBlock (a.b s))

def deficit (s : ℕ) : ℕ := 2*n + slots n k s - rk (a.low s)

theorem low_zero {Z : Dir K} : a.low s Z = 0 ↔
    variation a.q Z = 0 ∧ variation a.p Z = 0 ∧ ∀ j < s, dBlock (a.b j) Z = 0 := by
  change ((_,_),fun j : Fin s => dBlock (a.b j.val) Z) = ((0,0),0) ↔ _
  simp only [Prod.mk.injEq,funext_iff,Pi.zero_apply,Fin.forall_iff,and_assoc]

theorem low_mono (h : r ≤ s) {Z : Dir K} (hz : a.low s Z = 0) : a.low r Z = 0 := by
  rw [low_zero] at hz ⊢
  exact ⟨hz.1,hz.2.1,fun j hj => hz.2.2 j (hj.trans_le h)⟩

theorem low_succ {Z : Dir K} : a.low (s+1) Z = 0 ↔ a.low s Z = 0 ∧ dBlock (a.b s) Z = 0 := by
  refine ⟨fun hz => ⟨a.low_mono (Nat.le_succ _) hz,(a.low_zero.mp hz).2.2 s (Nat.lt_succ_self _)⟩,?_⟩
  rintro ⟨hz,hs⟩
  rw [low_zero] at hz ⊢
  refine ⟨hz.1,hz.2.1,fun j hj => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
  · exact hz.2.2 j h
  · exact hs

theorem deficit_eq (s : ℕ) : rk (a.low s) + a.deficit s = 2*n + slots n k s := by
  apply Nat.add_sub_of_le
  exact (rk_le _).trans_eq (finrank_prefix ..)

theorem deficit_succ (s : ℕ) : a.deficit (s+1) = a.deficit s + a.missing s := by
  have he : rk (a.low (s+1)) = rk ((a.low s).prod (dBlock (a.b s))) := by
    refine rk_congr fun Z => ?_
    simp [a.low_succ]
  have h := a.deficit_eq (s+1)
  rw [he,rk_prod,slots_succ K] at h
  have := a.deficit_eq s
  have ht := extra_add_loss (a.low s) (dBlock (a.b s))
  unfold missing
  omega

theorem deficit_mono (h : r ≤ s) : a.deficit r ≤ a.deficit s := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [deficit_succ]; exact Nat.le_add_right_of_le ih

theorem through_two (h : 3 ≤ s) :
    a.missing 0 + a.missing 1 + a.missing 2 ≤ a.deficit s := by
  apply le_trans _ (a.deficit_mono h)
  rw [deficit_succ,deficit_succ,deficit_succ]
  omega

end DataK
end Fuller.Algebraic
