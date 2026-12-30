module

public import Fuller.DualExtension

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Polynomial
open scoped DualNumber
variable {K : Type*} [Field K] {R : Subring (DualNumber K)}

variable [CharZero K]

theorem Graph.extend_one (h : Graph R) (x : K) :
    ∃ y : DualNumber K, proj K y = x ∧ ∀ q : Polynomial R,
      eval₂ (base R) x q = 0 → eval₂ R.subtype y q = 0 := by
  classical
  by_cases ha : ∃ d : ℕ, ∃ p : Polynomial R, p.natDegree = d ∧ p ≠ 0 ∧ eval₂ (base R) x p = 0
  · obtain ⟨p,hp,hne,he⟩ := Nat.find_spec ha
    have hm (q : Polynomial R) (hq : q ≠ 0) (hz : eval₂ (base R) x q = 0) :
        p.natDegree ≤ q.natDegree :=
      hp.le.trans (Nat.find_min' ha ⟨q,rfl,hq,hz⟩)
    have hd : p.natDegree ≠ 0 := by
      intro h₀
      obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp h₀
      rw [eval₂_C] at he
      exact hne (by rw [h.injective (he.trans (map_zero (base R)).symm), map_zero])
    have hder : derivative p ≠ 0 := by
      have hb : derivative (p.map (base R)) ≠ 0 := derivative_ne_zero.mpr
        (by rwa [natDegree_map_eq_of_injective h.injective])
      intro h₀
      exact hb (by simp [derivative_map,h₀])
    have hh : eval₂ (base R) x (derivative p) ≠ 0 :=
      fun hz => (natDegree_derivative_lt hd).not_ge (hm _ hder hz)
    obtain ⟨y,hy,hy'⟩ := lift_root he hh
    exact ⟨y,hy,eval_all_via_minimal h hne he hm (Nat.pos_of_ne_zero hd) hy'⟩
  · refine ⟨(x,0),rfl,fun q hq => ?_⟩
    have he : q = 0 := by_contra fun hne => ha ⟨_,q,rfl,hne,hq⟩
    rw [he]
    exact eval₂_zero R.subtype (TrivSqZeroExt.inl x)

theorem Graph.larger (h : Graph R) (x : K) :
    ∃ T : Subring (DualNumber K), R ≤ T ∧ Graph T ∧ ∃ y ∈ T, proj K y = x := by
  obtain ⟨y,hy,hq⟩ := h.extend_one x
  let f : Polynomial R →+* DualNumber K := eval₂RingHom R.subtype y
  refine ⟨RingHom.range (R := Polynomial R) f,?_,?_,y,?_,hy⟩
  · intro u hu
    exact ⟨C (⟨u,hu⟩ : R),eval₂_C R.subtype y⟩
  · rintro _ ⟨q,rfl⟩ h₀
    change proj K (eval₂ R.subtype y q) = 0 at h₀
    rw [proj_eval,hy] at h₀
    exact hq _ h₀
  · exact ⟨X,eval₂_X R.subtype y⟩

/-- Extend a partial graph in the dual numbers to a total graph. -/
theorem Graph.complete (h : Graph R) :
    ∃ T : Subring (DualNumber K), R ≤ T ∧ Graph T ∧ Function.Surjective (base T) := by
  have hc (c : Set (Subring (DualNumber K))) (hs : c ⊆ {T | Graph T})
      (hh : IsChain (· ≤ ·) c) (T : Subring (DualNumber K)) (ht : T ∈ c) :
      ∃ ub ∈ {T | Graph T}, ∀ z ∈ c, z ≤ ub := by
    refine ⟨sSup c,?_,fun _ hz => le_sSup hz⟩
    intro x hx he
    obtain ⟨S,hS,hx'⟩ := (Subring.mem_sSup_of_directedOn ⟨T,ht⟩ hh.directedOn).mp hx
    exact hs hS x hx' he
  obtain ⟨T,ht,hmax⟩ := zorn_le_nonempty₀ {T | Graph T} hc R h
  have hT : Graph T := hmax.1
  refine ⟨T,ht,hT,fun x => ?_⟩
  obtain ⟨U,hU,hg,y,hy,he⟩ := hT.larger x
  exact ⟨⟨y,hmax.2 hg hU hy⟩,he⟩

end Fuller.Algebraic
