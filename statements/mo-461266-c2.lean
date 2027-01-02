-- corrects: mo-461266
import Mathlib

/-!
# Lefschetz operators on bundle-valued forms
https://mathoverflow.net/questions/461266

Use the Hermitian base metric implicit in the scalar Lefschetz operator.
In a unitary coframe θ the fundamental form is i ∑ θⱼ ∧ θ̄ⱼ. This includes
the Kähler case. Neither closedness nor a connection is needed for these
order-zero operations. See Demailly, Hodge theory, §13, for the conventions
on bundle-valued forms.

We use the full exterior algebra, so that lowering at the boundary has a
literal zero value. The two types of covectors are complex linear and
conjugate linear on the complex tangent space, respectively.
-/
namespace OMA.S_mo_461266_c2
open scoped TensorProduct Manifold ContDiff ComplexConjugate
open Bundle
noncomputable section

abbrev Model (n : ℕ) := Fin n → ℂ
abbrev Letter (n : ℕ) := Fin n ×ₗ Bool
abbrev Index (n : ℕ) := Finset (Letter n)
variable {n r : ℕ}

def hol (j : Fin n) : Letter n := toLex (j, false)
def anti (j : Fin n) : Letter n := toLex (j, true)
def block (j : Fin n) : Index n := {hol j, anti j}

def degree (s : Index n) (k : Bool) : ℕ :=
  (s.filter fun a => (ofLex a).2 = k).card

variable (T : Type) [AddCommGroup T] [Module ℂ T]
abbrev Cot := Module.Dual ℂ T × (T →ₛₗ[starRingEnd ℂ] ℂ)
abbrev Ext := ExteriorAlgebra ℂ (Cot T)

structure Frame (n : ℕ) where
  basis : Module.Basis (Letter n) ℂ (Cot T)
  pureHol : ∀ j, (basis (hol j)).2 = 0
  pureAnti : ∀ j, (basis (anti j)).1 = 0
  conjugate : ∀ j v, (basis (anti j)).2 v = conj ((basis (hol j)).1 v)

variable {T}

def Frame.mono (b : Frame T n) : Module.Basis (Index n) ℂ (Ext T) :=
  b.basis.ExteriorAlgebra

/-- Each two-element index is already in holomorphic, antiholomorphic order. -/
def fundamental (b : Frame T n) : Ext T :=
  ∑ j : Fin n, Complex.I • b.mono (block j)

def metric (b : Frame T n) (u v : Ext T) : ℂ :=
  ∑ s, conj (b.mono.coord s u) * b.mono.coord s v

def up (b : Frame T n) : Ext T →ₗ[ℂ] Ext T :=
  LinearMap.mul ℂ _ (fundamental b)

def down (b : Frame T n) : Ext T →ₗ[ℂ] Ext T :=
  ∑ s, (∑ t, conj (b.mono.coord t (up b (b.mono s))) •
    b.mono.coord t).smulRight (b.mono s)

variable {W : Type} [AddCommGroup W] [Module ℂ W]

def coeff (b : Frame T n) (u : Ext T ⊗[ℂ] W) (s : Index n) : W :=
  TensorProduct.equivFinsuppOfBasisLeft b.mono u s

def pairing {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : Frame T n) (u v : Ext T ⊗[ℂ] F) : ℂ :=
  ∑ s, inner ℂ (coeff b u s) (coeff b v s)

def HasType (b : Frame T n) (u : Ext T ⊗[ℂ] W) (p q : ℕ) : Prop :=
  ∀ s, coeff b u s ≠ 0 → degree s false = p ∧ degree s true = q

variable {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]
  [IsManifold 𝓘(ℂ, Model n) ω X]

abbrev Tan (n : ℕ) {Y : Type} [TopologicalSpace Y] [ChartedSpace (Model n) Y] (x : Y) :=
  TangentSpace 𝓘(ℂ, Model n) x

/-- Smooth local unitary coframes presenting the base metric. On overlaps
the fundamental two-form and the induced exterior metric agree. The frame
indexed by x is used only on U x. Smoothness is real smoothness. -/
structure UnitaryAtlas (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℂ, Model n) ω X] where
  U : X → Set X
  isOpen : ∀ x, IsOpen (U x)
  mem : ∀ x, x ∈ U x
  frame : X → (y : X) → Frame (Tan n y) n
  smooth : ∀ x z j (v : Model n),
    ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞
      (fun y => ((frame x y).basis (hol j)).1
        ((trivializationAt (Model n) (Tan n : X → Type) z).symmₗ ℂ y v))
      (U x ∩ (trivializationAt (Model n) (Tan n : X → Type) z).baseSet)
  sameForm : ∀ x y, y ∈ U x → fundamental (frame x y) = fundamental (frame y y)
  sameMetric : ∀ x y, y ∈ U x → metric (frame x y) = metric (frame y y)

variable (V : X → Type) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace (Model r) V)] [FiberBundle (Model r) V]
  [VectorBundle ℂ (Model r) V]

/-- Smoothness of the Hermitian metric in holomorphic bundle charts. -/
def SmoothMetric (n r : ℕ) {Y : Type} [TopologicalSpace Y] [ChartedSpace (Model n) Y]
    (E : Y → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (Model r) E)] [FiberBundle (Model r) E]
    [VectorBundle ℂ (Model r) E] : Prop :=
  ∀ z : Y, ∀ v w : Model r,
    let e := trivializationAt (Model r) E z
    ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞
      (fun y => inner ℂ (e.symmₗ ℂ y v) (e.symmₗ ℂ y w)) e.baseSet

variable {V}
abbrev FieldOfForms (_a : UnitaryAtlas n X) (V : X → Type)
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)] :=
  (x : X) → Ext (Tan n x) ⊗[ℂ] V x

/-- Smooth in the local exterior frame and the holomorphic bundle charts. -/
def SmoothForm (r : ℕ) (a : UnitaryAtlas n X)
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
    [TopologicalSpace (TotalSpace (Model r) E)] [FiberBundle (Model r) E]
    [VectorBundle ℂ (Model r) E] (u : FieldOfForms a E) : Prop :=
  ∀ x z s (j : Fin r),
    let e := trivializationAt (Model r) E z
    ContMDiffOn 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞
      (fun y => e.linearMapAt ℂ y (coeff (a.frame x y) (u y) s) j)
      (a.U x ∩ e.baseSet)

def L (a : UnitaryAtlas n X) (u : FieldOfForms a V) : FieldOfForms a V :=
  fun x => (up (a.frame x x)).rTensor (V x) (u x)

def Λ (a : UnitaryAtlas n X) (u : FieldOfForms a V) : FieldOfForms a V :=
  fun x => (down (a.frame x x)).rTensor (V x) (u x)

/-- Wedge by the fundamental form and its dual descend to smooth V-valued
forms, are pointwise adjoints and natural in the bundle coefficients, and
shift bidegree by ±(1,1). In particular the dual vanishes on Ω⁰¹(V). -/
theorem main : ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold 𝓘(ℂ, Model n) ω X] (a : UnitaryAtlas n X)
    (V : X → Type) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [TopologicalSpace (TotalSpace (Model r) V)] [FiberBundle (Model r) V]
    [VectorBundle ℂ (Model r) V] [ContMDiffVectorBundle ω (Model r) V 𝓘(ℂ, Model n)],
    SmoothMetric n r V → ∀ u : FieldOfForms a V,
    (SmoothForm r a u → SmoothForm r a (L a u) ∧ SmoothForm r a (Λ a u)) ∧
    (∀ x y, y ∈ a.U x →
      L a u y = (up (a.frame x y)).rTensor (V y) (u y) ∧
      Λ a u y = (down (a.frame x y)).rTensor (V y) (u y)) ∧
    (∀ x v, pairing (a.frame x x) (L a u x) v =
      pairing (a.frame x x) (u x) ((down (a.frame x x)).rTensor (V x) v)) ∧
    (∀ x (F : Type) [AddCommGroup F] [Module ℂ F] (f : V x →ₗ[ℂ] F),
      f.lTensor _ (L a u x) = (up (a.frame x x)).rTensor F (f.lTensor _ (u x)) ∧
      f.lTensor _ (Λ a u x) = (down (a.frame x x)).rTensor F (f.lTensor _ (u x))) ∧
    (∀ p q, (∀ x, HasType (a.frame x x) (u x) p q) →
      (∀ x, HasType (a.frame x x) (L a u x) (p+1) (q+1)) ∧
      (∀ x s, coeff (a.frame x x) (Λ a u x) s ≠ 0 →
        degree s false + 1 = p ∧ degree s true + 1 = q)) ∧
    ((∀ x, HasType (a.frame x x) (u x) 0 1) → Λ a u = 0) := by sorry
end
end OMA.S_mo_461266_c2
