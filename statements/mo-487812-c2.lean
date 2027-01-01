-- corrects: mo-487812
import Mathlib

namespace OMA.S_mo_487812_c2

open scoped TensorProduct
noncomputable section

abbrev U (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

variable {k V F : Type} [Field k] [AddCommGroup V] [Module k V] [Ring F] [Algebra k F]

/-- Concatenation of two letters in the tensor algebra. -/
def word (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] V →ₗ[k] TensorAlgebra k V :=
  (TensorProduct.lift (LinearMap.mul k (TensorAlgebra k V))).comp
    (TensorProduct.map (TensorAlgebra.ι k) (TensorAlgebra.ι k))

abbrev letter (q : TensorAlgebra k V →ₐ[k] F) :=
  q.toLinearMap.comp (TensorAlgebra.ι k)

/-- The image of the homogeneous words of length m. -/
def part (q : TensorAlgebra k V →ₐ[k] F) (m : ℕ) : Submodule k F :=
  (LinearMap.range (letter q)) ^ m

/-- Index i stands for the free term in homological degree i+1. -/
abbrev P (F : Type) (b : ℕ → ℕ) (i : ℕ) := Fin (b i) → F

def piece (q : TensorAlgebra k V →ₐ[k] F) (b : ℕ → ℕ) (i m : ℕ) :
    Submodule k (P F b i) :=
  if i + 1 ≤ m then Submodule.pi Set.univ (fun _ => part q (m - (i + 1))) else ⊥

/-- A graded linear free resolution of the augmentation module, exact in
each internal degree. The coordinates u and j express the usual first free
term F ⊗ V in degrees one and two. No equivariance of these coordinates
is assumed. The group acts linearly on each term, compatibly with left
multiplication by letters. We do not assume an algebra action on F. -/
structure Resolution {n : ℕ} (ρ : Representation k (U n) V)
    (q : TensorAlgebra k V →ₐ[k] F) where
  b : ℕ → ℕ
  ε : F →ₐ[k] k
  aug : ∀ v, ε (letter q v) = 0
  first : P F b 0 →ₗ[F] F
  d : ∀ i, P F b (i+1) →ₗ[F] P F b i
  first_deg : ∀ m x, x ∈ piece q b 0 m → first x ∈ part q m
  d_deg : ∀ i m x, x ∈ piece q b (i+1) m → d i x ∈ piece q b i m
  exact_aug : ∀ m x, x ∈ part q m → (ε x = 0 ↔ ∃ y ∈ piece q b 0 m, first y = x)
  exact_first : ∀ m x, x ∈ piece q b 0 m →
    (first x = 0 ↔ ∃ y ∈ piece q b 1 m, d 0 y = x)
  exact_d : ∀ i m x, x ∈ piece q b (i+1) m →
    (d i x = 0 ↔ ∃ y ∈ piece q b (i+2) m, d (i+1) y = x)
  base : Representation k (U n) F
  act : ∀ i, Representation k (U n) (P F b i)
  base_deg : ∀ g m x, x ∈ part q m → base g x ∈ part q m
  act_deg : ∀ i g m x, x ∈ piece q b i m → act i g x ∈ piece q b i m
  on_letters : ∀ g v, base g (letter q v) = letter q (ρ g v)
  compatible : ∀ i g v x, act i g (letter q v • x) = letter q (ρ g v) • act i g x
  eq_aug : ∀ g x, ε (base g x) = ε x
  eq_first : ∀ g x, first (act 0 g x) = base g (first x)
  eq_d : ∀ i g x, d i (act (i+1) g x) = act i g (d i x)
  u : V →ₗ[k] P F b 0
  u_deg : ∀ v, u v ∈ piece q b 0 1
  u_first : ∀ v, first (u v) = letter q v
  j : V ⊗[k] V →ₗ[k] P F b 0
  j_pure : ∀ v w, j (v ⊗ₜ[k] w) = letter q v • u w
  j_inj : Function.Injective j
  j_range : LinearMap.range j = piece q b 0 2

/-- For a quadratic quotient, the second differential identifies the
degree-two free generators equivariantly with the quadratic relations.
Consequently the entire defining ideal is stable under U(n).
Source https://mathoverflow.net/questions/487812 -/
theorem main : ∀ {k V F : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Ring F] [Algebra k F] {n : ℕ}
    (ρ : Representation k (U n) V) (I : TwoSidedIdeal (TensorAlgebra k V))
    (q : TensorAlgebra k V →ₐ[k] F), Function.Surjective q → I = TwoSidedIdeal.ker q →
    I = TwoSidedIdeal.span (word k V '' {t | word k V t ∈ I}) →
    ∀ r : Resolution ρ q,
    (∀ t, word k V t ∈ I ↔ ∃! z, z ∈ piece q r.b 1 2 ∧ r.d 0 z = r.j t) ∧
    (∀ z ∈ piece q r.b 1 2, ∃! t, word k V t ∈ I ∧ r.d 0 z = r.j t) ∧
    (∀ g z t, r.d 0 z = r.j t →
      r.d 0 (r.act 1 g z) = r.j (TensorProduct.map (ρ g) (ρ g) t)) ∧
    ∀ g x, x ∈ I → TensorAlgebra.lift k ((TensorAlgebra.ι k).comp (ρ g)) x ∈ I := by
  sorry

end
end OMA.S_mo_487812_c2
