module

public import Fuller.JetCoordinates
public import Fuller.StartIncidence

@[expose] public section
noncomputable section
open Set Filter Module

namespace Fuller.Algebraic

set_option autoImplicit false

open Geometry
open scoped RealInnerProductSpace
variable {n k r s : ℕ}

variable {I : Type} {K : Type} [Field K]

/-- A flattened coordinate vector agrees with the given arrays up to
the indicated order. No condition on the tail of the arrays. -/
structure Reads (a : DataK K n k) (f : LLabel n k r → K) : Prop where
  pos (l) : f (.inl (.inl l)) = a.q l
  cov (l) : f (.inr l) = a.p l
  entries {s : ℕ} (h : s < r+1) (i J l) : f (label h i J l) = a.b s i J l

theorem Reads.rank [Algebra ℝ K] {a : DataK K n k} {f : LLabel n k r → K}
    (h : Reads a f) : rk (variation f) = rk (a.low (r+1)) := by
  refine rk_congr fun D => ?_
  rw [variation_zero,DataK.low_zero,variation_zero,variation_zero]
  constructor
  · intro hd
    exact ⟨fun l => by rw [← h.pos]; exact hd _,fun l => by rw [← h.cov]; exact hd _,
      fun s hs => dBlock_zero.mpr fun i J l => by rw [← h.entries hs]; exact hd _⟩
  · rintro ⟨hq,hp,hb⟩ ((l|⟨i,⟨⟨s,hs⟩,J⟩,l⟩)|l)
    · rw [h.pos,hq]
    · change D (f (label hs i J l)) = 0
      rw [h.entries hs]
      exact dBlock_zero.mp (hb s hs) i J l
    · rw [h.cov,hp]

def packed (U : Ultrafilter I) (x : I → Lift n k r) := dataU U (fun i => data (x i))

def flat (U : Ultrafilter I) (x : I → Lift n k r) := values U (fun i => liftCoord (x i))

theorem packed_reads (U : Ultrafilter I) (x : I → Lift n k r) :
    Reads (packed U x) (flat U x) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro s hs i J l
  change atU U (fun t => liftCoord (x t) (label hs i J l)) =
    atU U (fun t => (data (x t)).b s i J l)
  simp only [lift_b]

theorem truncated_reads (U : Ultrafilter I) (x : I → Lift n k (r+1)) :
    Reads (packed U x) (flat U (fun i => truncate (x i))) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro s hs i J l
  change atU U (fun t => liftCoord (truncate (x t)) (label hs i J l)) =
    atU U (fun t => (data (x t)).b s i J l)
  simp only [lift_b,truncate_b _ hs]

theorem packed_initial (U : Ultrafilter I) (m : ℕ) (x : I → Lift n k (2+m))
    (hx : ∀ᶠ i in (U : Filter I), x i ∈ incidence false m) : ∃ w, (packed U x).Start w :=
  start_incidence_up U m x hx

theorem packed_motion (U : Ultrafilter I) (x : I → Lift n k (r+1)) (v : I → E k)
    {D : Dir (Ultra U)}
    (h : variation (flat U (fun i => truncate (x i))) D =
      flat U (fun i => total (x i) (v i))) :
    (packed U x).Motion (r+1) D (values U (fun i => realVec (v i))) := by
  let a := packed U x
  let w := values U (fun i => realVec (v i))
  let y := fun i => total (x i) (v i)
  let b := packed U y
  have he (l) : D (flat U (fun i => truncate (x i)) l) = flat U y l := congrFun h l
  have hl := truncated_reads U x
  have hr := packed_reads U y
  have hq : variation a.q D = b.q := funext fun i => by
    rw [variation_apply,← hl.pos,← hr.pos,he]
  have hp : variation a.p D = b.p := funext fun i => by
    rw [variation_apply,← hl.cov,← hr.cov,he]
  have hb (s) (hs : s < r+1) : dBlock (a.b s) D = b.b s := by
    funext i J l
    rw [dBlock_apply,← hl.entries hs,← hr.entries hs,he]
  refine ⟨⟨hq.trans ?_,fun s hs => (hb s hs).trans ?_⟩,?_⟩
  · change values U (fun i => (data (total (x i) (v i))).q) = a.W w
    simp only [data_total_q,values_W]
    rfl
  · change blockU U (fun i => (data (total (x i) (v i))).b s) = contract (a.W w) (a.b (s+1))
    simp only [data_total_b _ _ hs,blockU_contract,values_W]
    rfl
  · intro z
    obtain ⟨g,rfl⟩ := values_surj U z
    change row (variation a.p D) (values U g) = -a.P (a.A w (values U g))
    rw [hp]
    change (dataU U (fun i => data (y i))).P (values U g) =
      -(dataU U (fun i => data (x i))).P
        ((dataU U (fun i => data (x i))).A (values U (fun i => realVec (v i))) (values U g))
    rw [← values_A,← atU_P,← atU_P]
    simp only [y,data_total_P,atU_neg]

end Fuller.Algebraic
