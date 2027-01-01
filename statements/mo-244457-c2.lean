-- corrects: mo-244457
import Mathlib

/-!
https://mathoverflow.net/questions/244457
We use cellular cohomology with constant complex coefficients. In each product
fiber take the vertex at 1 and one oriented edge, parametrized by the circle
itself (the interval with its ends identified). The trivial line connection
identifies coefficients by the identity along every path.
-/
namespace OMA.S_mo_244457_c2
noncomputable section

def projection : Circle × Circle → Circle := Prod.fst
abbrev Fiber (x : Circle) := {p // projection p = x}
def loop (x : Circle) (z : Circle) : Fiber x := ⟨(x,z), rfl⟩
abbrev Vertex (x : Circle) := {p : Fiber x // p = loop x 1}
abbrev Edge (x : Circle) := {e : Circle → Fiber x // e = loop x}
def base (x : Circle) : Vertex x := ⟨loop x 1, rfl⟩
def cell (x : Circle) : Edge x := ⟨loop x, rfl⟩
abbrev C₀ (x : Circle) := Vertex x → ℂ
abbrev C₁ (x : Circle) := Edge x → ℂ

/-- Both ends of the oriented interval attach at the marked point. -/
def boundaryPoint {x : Circle} (e : Edge x) : Vertex x :=
  ⟨e.val 1, congrFun e.property 1⟩

def δ (x : Circle) : C₀ x →ₗ[ℂ] C₁ x where
  toFun f e := f (boundaryPoint e) - f (base x)
  map_add' f g := by ext e; simp; ring
  map_smul' a f := by ext e; simp [mul_sub]

abbrev H₀ (x : Circle) := LinearMap.ker (δ x)
abbrev H₁ (x : Circle) := C₁ x ⧸ LinearMap.range (δ x)

/-- Horizontal identification from the fiber over x to the fiber over y. -/
def horizontal {x : Circle} (y : Circle) (p : Fiber x) : Fiber y := loop y p.val.2

def pull₀ (x y : Circle) : C₀ y →ₗ[ℂ] C₀ x where
  toFun f p := f ⟨horizontal y p.val, by rw [p.property]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pull₁ (x y : Circle) : C₁ y →ₗ[ℂ] C₁ x where
  toFun f e := f ⟨horizontal y ∘ e.val, by rw [e.property]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Backward parallel transport on the two cohomology groups. -/
def gm₀ (x y : Circle) : H₀ y →ₗ[ℂ] H₀ x where
  toFun f := ⟨pull₀ x y f.val, by
    apply LinearMap.mem_ker.mpr
    funext e
    obtain ⟨_, rfl⟩ := e
    exact sub_self (f.val (base y))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gm₁ (x y : Circle) : H₁ y →ₗ[ℂ] H₁ x :=
  (LinearMap.range (δ y)).mapQ (LinearMap.range (δ x)) (pull₁ x y) (by
    rintro _ ⟨f, rfl⟩
    exact ⟨pull₀ x y f, by funext e; obtain ⟨_, rfl⟩ := e; rfl⟩)

def unit₀ (x : Circle) : H₀ x :=
  ⟨fun _ => 1, LinearMap.mem_ker.mpr (by funext; exact sub_self _)⟩

def unit₁ (x : Circle) : H₁ x :=
  (LinearMap.range (δ x)).mkQ (fun _ => 1)

def coord₀ (x : Circle) : H₀ x →ₗ[ℂ] ℂ :=
  (LinearMap.proj (base x)).comp (LinearMap.ker (δ x)).subtype

def coord₁ (x : Circle) : H₁ x →ₗ[ℂ] ℂ :=
  (LinearMap.range (δ x)).liftQ (LinearMap.proj (cell x)) (by
    rintro _ ⟨f, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_self (f (base x))))

/-- Differentiate a section transported back to x along the angular line.
On a frame section this gives the corresponding connection one-form. -/
def nabla (P : Circle → Circle → ℂ) (x : Circle) (u : ℝ) : ℂ :=
  deriv (fun t : ℝ => P x (x * Circle.exp (t * u))) 0

def A₀ := nabla fun x y => coord₀ x (gm₀ x y (unit₀ y))
def A₁ := nabla fun x y => coord₁ x (gm₁ x y (unit₁ y))

/-- dA + A ∧ A in commuting angular vector fields on a line summand. -/
def curvature (A : Circle → ℝ → ℂ) (x : Circle) (u v : ℝ) : ℂ :=
  deriv (fun t : ℝ => A (x * Circle.exp (t * u)) v) 0 -
  deriv (fun t : ℝ => A (x * Circle.exp (t * v)) u) 0 +
  (A x u * A x v - A x v * A x u)

/-- Degree 2k component of exp(F/(2πi)) on one line. -/
def component (A : Circle → ℝ → ℂ) (k : ℕ) (x : Circle) (v : Fin (k*2) → ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ k / ((k.factorial : ℂ) * 2^k)) *
  ∑ σ : Equiv.Perm (Fin (k*2)), (((σ.sign : ℤˣ) : ℤ) : ℂ) *
    ∏ i : Fin k, curvature A x (v (σ (finProdFinEquiv (i,(0 : Fin 2)))))
      (v (σ (finProdFinEquiv (i,(1 : Fin 2)))))

/-- The frame identifies each graded piece with a complex line. Transport
preserves both frames. Supertrace subtracts the odd block, trace adds it. -/
theorem main :
    (∀ x : Circle, Function.Bijective (coord₀ x) ∧ Function.Bijective (coord₁ x)) ∧
    (∀ x y : Circle, gm₀ x y (unit₀ y) = unit₀ x ∧ gm₁ x y (unit₁ y) = unit₁ x) ∧
    (∀ x u, A₀ x u = 0 ∧ A₁ x u = 0) ∧
    ∀ (k : ℕ) (x : Circle) (v : Fin (k*2) → ℝ),
      component A₀ k x v - component A₁ k x v = 0 ∧
      component A₀ k x v + component A₁ k x v = if k = 0 then 2 else 0 := by sorry

end
end OMA.S_mo_244457_c2
