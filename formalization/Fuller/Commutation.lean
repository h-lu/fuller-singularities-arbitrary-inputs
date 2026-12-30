module

public import Fuller.Prefix
public import Mathlib.RingTheory.Derivation.Lie

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

variable {K : Type} [Field K] [Algebra ℝ K] {n k r s : ℕ}

theorem variation_apply (x : VecK K n) (Z : Dir K) (i : Fin n) :
    variation x Z i = Z (x i) := rfl

theorem dBlock_apply (B : Block K n k r) (Z : Dir K) (i J l) :
    dBlock B Z i J l = Z (B i J l) := rfl

theorem variation_comm (x : VecK K n) {Z : Dir K} (D : Dir K) (hz : variation x Z = 0) :
    variation x ⁅Z,D⁆ = variation (variation x D) Z := by
  funext i
  rw [variation_apply,Derivation.commutator_apply,variation_zero.mp hz i,map_zero,sub_zero]
  rfl

theorem block_comm (B : Block K n k r) {Z : Dir K} (D : Dir K) (hz : dBlock B Z = 0) :
    dBlock B ⁅Z,D⁆ = dBlock (dBlock B D) Z := by
  funext i J l
  rw [dBlock_apply,Derivation.commutator_apply,dBlock_zero.mp hz i J l,map_zero,sub_zero]
  rfl

theorem dBlock_contract (B : Block K n k (r+1)) (W : VecK K n) (Z : Dir K) :
    dBlock (contract W B) Z = contract W (dBlock B Z) + contract (variation W Z) B := by
  funext i J l
  simp only [dBlock_apply,Pi.add_apply,contract_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,map_sum,Z.leibniz,Finset.sum_add_distrib,variation_apply]
  simp only [mul_comm]

namespace DataK

/-- The base and array components of the total velocity. -/
structure Advances (a : DataK K n k) (s : ℕ) (D : Dir K) (W : VecK K n) : Prop where
  position : variation a.q D = W
  array : ∀ j < s, dBlock (a.b j) D = contract W (a.b (j+1))

variable {a : DataK K n k} {D Z : Dir K} {W : VecK K n}

theorem Advances.bracket (h : a.Advances s D W) (hr : r < s)
    (hz : a.low (r+1) Z = 0) (hw : variation W Z = 0) :
    dBlock (a.b r) ⁅Z,D⁆ = contract W (dBlock (a.b (r+1)) Z) := by
  rw [block_comm _ _ (a.low_succ.mp hz).2,h.array _ hr,dBlock_contract,hw,contract_zero,add_zero]

theorem Advances.fixed (h : a.Advances s D W) (hr : r < s) (hz : a.low (r+1) Z = 0)
    (hw : variation W Z = 0) (hp : variation (variation a.p D) Z = 0) :
    a.low r ⁅Z,D⁆ = 0 := by
  obtain ⟨hq,hp',hb⟩ := a.low_zero.mp hz
  refine a.low_zero.mpr ⟨?_,?_,fun j hj => ?_⟩
  · rw [variation_comm _ _ hq,h.position,hw]
  · rw [variation_comm _ _ hp',hp]
  · rw [h.bracket (hj.trans hr) (a.low_mono (by omega) hz) hw,hb _ (by omega),map_zero]

theorem Advances.pullback (h : a.Advances s D W) (hr : r < s) (hW : W ≠ 0)
    {V : Type} [AddCommGroup V] [Module K V] (v : Dir K →ₗ[K] V)
    (hf : ∀ Z, a.low (r+1) Z = 0 → v Z = 0 →
      variation W Z = 0 ∧ variation (variation a.p D) Z = 0) :
    a.missing r ≤ loss ((a.low (r+1)).prod v) (dBlock (a.b (r+1))) := by
  unfold missing loss
  refine loss_map (contract W) (contract_surjective W hW) fun Z hz => ?_
  have hz' : a.low (r+1) Z = 0 ∧ v Z = 0 := by simpa using hz
  obtain ⟨hw,hp⟩ := hf _ hz'.1 hz'.2
  exact ⟨⁅Z,D⁆,h.fixed hr hz'.1 hw hp,h.bracket hr hz'.1 hw⟩

/-- If the next array is free, the deficit in every earlier order is bounded
by the remaining variation of the control. This telescopes without iteration
of real secants or additional smoothness assumptions. -/
theorem Advances.telescope (h : a.Advances s D W) (hr : r ≤ s) (hW : W ≠ 0)
    {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (v : Dir K →ₗ[K] V) (ht : a.missing s = 0)
    (hf : ∀ Z, a.low (r+1) Z = 0 → v Z = 0 →
      variation W Z = 0 ∧ variation (variation a.p D) Z = 0) :
    a.missing r ≤ extra (a.low (r+1)) v := by
  induction hr using Nat.decreasingInduction with
  | self => rw [ht]; exact Nat.zero_le _
  | of_succ r hr ih =>
    have hs := ih fun Z hz => hf Z (a.low_mono (Nat.le_succ _) hz)
    have hp := h.pullback hr hW v hf
    have he := loss_swap (a.low (r+1)) (dBlock (a.b (r+1))) v
    have hm : extra ((a.low (r+1)).prod (dBlock (a.b (r+1)))) v =
        extra (a.low (r+1+1)) v := extra_congr (fun Z => by simp [a.low_succ]) v
    rw [hm] at he
    unfold missing at hs
    omega

end DataK
end Fuller.Algebraic
