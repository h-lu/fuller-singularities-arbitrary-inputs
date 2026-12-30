module

public import Fuller.Model
public import Mathlib.Data.Fintype.Vector

/-! Proof-side coordinate definitions from the reviewed companion. -/

@[expose] public section
noncomputable section
open Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace Fuller.Geometry

set_option autoImplicit false

/-- One unordered list of coordinate directions of length at most r. -/
abbrev Index (n r : ℕ) := Σ i : Fin (r + 1), Sym (Fin n) i.val

/-- All symmetric partial derivatives from degree zero to r, with no factorials. -/
abbrev Arrays (n k r : ℕ) := Fin (k + 1) → Index n r → E n

/-- Coordinates (q,A) of the jet of a tuple. -/
abbrev Jet (n k r : ℕ) := E n × Arrays n k r

/-- Coordinates ((q,A),p) of a lifted jet before restriction to p ≠ 0. -/
abbrev Lift (n k r : ℕ) := Jet n k r × (E n →L[ℝ] ℝ)

variable {n k r : ℕ}

/-- Order-zero index. -/
def emptyIdx : Index n r := ⟨0, Sym.nil⟩

/-- Regard a partial in order r as a partial in order r+1. -/
def keep (I : Index n r) : Index n (r + 1) := ⟨I.1.castSucc, I.2⟩

/-- Append one derivative in coordinate direction l. -/
def extra (l : Fin n) (I : Index n r) : Index n (r + 1) :=
  ⟨I.1.succ, Sym.cons l I.2⟩

/-- Evaluate a mixed partial in the standard basis, sorting only to pick an ordering. -/
def mixed (g : E n → E n) (y : E n) (I : Index n r) : E n :=
  let dirs := I.2.toMultiset.sort
  iteratedFDeriv ℝ dirs.length g y (fun j => EuclideanSpace.single (dirs.get j) 1)

/-- Actual jet section in the chart at a. Evaluate only on its target. -/
def sectionJet {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (r : ℕ) (f : Fields n k M) (a : M) (y : E n) :
    Jet n k r := (y, fun i => mixed (localField a (f i)) y)

/-- The actual xᵣ(t) on the time set where q(t) belongs to the chart at a. -/
def liftedJet {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (r : ℕ) (f : Fields n k M) (a : M) {q : ℝ → M}
    (p : Costate n q) (t : ℝ) : Lift n k r :=
  (sectionJet r f a (chartAt (E n) a (q t)), localCostate a p t)

/-- Dropping the last derivative array retains q and the entire covector. -/
def truncate (X : Lift n k (r + 1)) : Lift n k r :=
  ((X.1.1, fun i I => X.1.2 i (keep I)), X.2)

/-- Field value in the order-zero slots. -/
def value (A : Arrays n k r) (i : Fin (k + 1)) := A i emptyIdx

/-- Spatial derivative of the ith field, reconstructed from its columns. -/
def jac (A : Arrays n k (r + 1)) (i : Fin (k + 1)) : E n →L[ℝ] E n :=
  ∑ l : Fin n, (EuclideanSpace.proj l).smulRight (A i (extra l emptyIdx))

/-- Velocity W for fixed control v, including the drift. -/
def baseVelocity (A : Arrays n k r) (v : E k) : E n :=
  value A 0 + ∑ i : Fin k, v i • value A i.succ

/-- Spatial derivative of the frozen-control velocity. -/
def jacVelocity (A : Arrays n k (r + 1)) (v : E k) : E n →L[ℝ] E n :=
  jac A 0 + ∑ i : Fin k, v i • jac A i.succ

/-- The total velocity (3.1). The last array is contracted against W.
Auxiliary smooth arcs may use unrestricted v. -/
def total (X : Lift n k (r + 1)) (v : E k) : Lift n k r :=
  let A := X.1.2
  let W := baseVelocity A v
  ((W, fun i I => ∑ l : Fin n, W l • A i (extra l I)), -X.2.comp (jacVelocity A v))

/-- The open lifted domain. Only the frame proof restricts the tuple rank. -/
def allowed (frames : Bool) (X : Lift n k r) : Prop :=
  X.2 ≠ 0 ∧ (frames = true → LinearIndependent ℝ (value X.1.2))

/-- The switching vector h. -/
def switching (X : Lift n k r) : E k :=
  WithLp.toLp 2 fun i => X.2 (value X.1.2 i.succ)

/-- Covector applied to [fᵢ,fⱼ] = Dfⱼ fᵢ − Dfᵢ fⱼ. -/
def bracket (X : Lift n k (r + 1)) (i j : Fin (k + 1)) : ℝ :=
  let A := X.1.2
  X.2 (jac A j (value A i) - jac A i (value A j))

/-- The drift brackets a. -/
def drift (X : Lift n k (r + 1)) : E k :=
  WithLp.toLp 2 fun i => bracket X 0 i.succ

/-- H as a linear map with column j equal to (p[fᵢ,fⱼ])ᵢ. -/
def goh (X : Lift n k (r + 1)) : E k →L[ℝ] E k :=
  ∑ j : Fin k, (EuclideanSpace.proj j).smulRight
    (WithLp.toLp 2 fun i : Fin k => bracket X i.succ j.succ)

/-- Compatible minimum-norm control w on a first jet, specified without a choice
of pseudoinverse. Orthogonality to the kernel selects the center of the ball slice. -/
def center (Y : Lift n k 1) (w : E k) : Prop :=
  goh Y w = drift Y ∧ ‖w‖ ≤ 1 ∧ ∀ z : E k, goh Y z = 0 → ⟪w, z⟫ = 0

/-- On compatible corank-one jets, Lᵥ(e·a) = e·(Lᵥa − (LᵥH)w).
Differentiating eᵀH = 0 and substituting a = Hw supplies the moving-kernel term.
Only w and the displayed vector e are frozen in this residual formula. -/
def alphaRate (X : Lift n k 2) (e w v : E k) : ℝ :=
  ⟪e, fderiv ℝ (fun Y : Lift n k 1 => drift Y - goh Y w) (truncate X) (total X v)⟫

/-- The product in (2.5) tests both ends, including the double root at ρ = 0. -/
def endpointEquation (b c ρ : ℝ) : Prop := (b + ρ * c) * (b - ρ * c) = 0

/-- The endpoint test (2.5), including b = 0 when the segment is a singleton. -/
def endpoint (X : Lift n k 2) (w : E k) : Prop :=
  ∃ e : E k, ‖e‖ = 1 ∧ goh (truncate X) e = 0 ∧ ⟪e, drift (truncate X)⟫ = 0 ∧
    let b := alphaRate X e w w
    let c := alphaRate X e w (w + e) - b
    let ρ := Real.sqrt (1 - ‖w‖ ^ 2)
    endpointEquation b c ρ

/-- First-accumulation locus B, or B* when frames is false. No extra test at d ≥ 2. -/
def initial (frames : Bool) : Set (Lift n k 2) :=
  {X | allowed frames X ∧ switching X = 0 ∧
    let Y := truncate X
    let d := Module.finrank ℝ (LinearMap.ker (goh Y).toLinearMap)
    ∃ w, center Y w ∧ (d = 0 → ‖w‖ = 1) ∧ (d = 1 → endpoint X w)}

/-- Paratingent cone (3.4), with both points of the secant moving and signed time. -/
def secants (S : Set (Lift n k r)) (x w : Lift n k r) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, ∃ z ∈ S, ∃ θ : ℝ,
    ‖y - x‖ < ε ∧ ‖z - x‖ < ε ∧ 0 < |θ| ∧ |θ| < ε ∧
    ‖z - y - θ • w‖ < ε * |θ|

/-- Operation P in (3.5). The previous incidence is retained and v is in the ball. -/
def prolong (frames : Bool) (S : Set (Lift n k r)) : Set (Lift n k (r + 1)) :=
  {X | allowed frames X ∧ truncate X ∈ S ∧
    ∃ v : E k, ‖v‖ ≤ 1 ∧ secants S (truncate X) (total X v)}

/-- Index m here means S_(m+1) in (4.4), lying in lifted order m+2. -/
def incidence (frames : Bool) : (m : ℕ) → Set (Lift n k (2 + m))
  | 0 => initial frames
  | m + 1 => prolong frames (incidence frames m)

/-- Project away p after normalizing by positive scaling. No sign identification. -/
def projected (S : Set (Lift n k r)) : Set (Jet n k r) :=
  {Z | ∃ p : E n →L[ℝ] ℝ, ‖p‖ = 1 ∧ (Z, p) ∈ S}

/-- The order-zero high-input locus before projection, with no field rank filter. -/
def zeroLocus : Set (Lift n k 0) := {X | allowed false X ∧ switching X = 0}

section Avoidance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- Require the actual section to miss Z in each chart, only on its target. -/
def avoids (f : Fields n k M) (Z : Set (Jet n k r)) : Prop :=
  ∀ a : M, ∀ y ∈ (chartAt (E n) a).target, sectionJet r f a y ∉ Z

/-- Proposed witness in §4. No assertion of openness, density or a time bound. -/
def frameSet : Set (Frame n k M) :=
  {f | avoids f.val (projected (incidence true (bound n k)))}

/-- Proposed witness in §5. At k ≥ 2n only the order-zero locus is used. -/
def productSet : Set (Fields n k M) :=
  if 2 * n ≤ k then {f | avoids f (projected zeroLocus)}
  else {f | avoids f (projected (incidence false (bound n k)))}

end Avoidance

/-- Local defining equations of a smooth piece. Their rank is tested at z.
The domain of the equations can always be restricted to the open neighborhood V. -/
def patch {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (S : Set J) (z : J) {c : ℕ} (g : J → E c) : Prop :=
  ∃ V : Set J, IsOpen V ∧ z ∈ V ∧ ContDiffOn ℝ ∞ g V ∧
    (∀ y ∈ V, y ∈ S ↔ g y = 0) ∧ Function.Surjective (fderiv ℝ g z)

/-- Smooth frontier stratification of Z in the open chart domain D.
Semialgebraic existence and all numerical bounds are separate proof obligations. -/
def stratifies {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    (D Z : Set J) {m : ℕ} (S : Fin m → Set J) (c : Fin m → ℕ) : Prop :=
  IsOpen D ∧ Z ⊆ D ∧ (Z = ⋃ i, S i) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧
  (∀ i, (S i).Nonempty ∧ ∀ z ∈ S i, ∃ g : J → E (c i), patch (S i) z g) ∧
  ∀ i j, i ≠ j → (S j ∩ closure (S i)).Nonempty → S j ⊆ closure (S i) ∧ c i < c j

/-- Transversality on an open coordinate domain U via a regular local equation
at each contact. Use with a jet section or the evaluation including parameters. -/
def transverse {P J : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup J] [NormedSpace ℝ J] (U : Set P) (F : P → J)
    (S : Set J) (c : ℕ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ F U ∧
  ∀ x ∈ U, F x ∈ S → ∃ g : J → E c,
    patch S (F x) g ∧ Function.Surjective (fderiv ℝ (g ∘ F) x)

end Fuller.Geometry
