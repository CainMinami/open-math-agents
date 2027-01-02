-- corrects: mo-229941
import Mathlib

/-!
# Continuous cohomology via model category: homogeneous and inhomogeneous bar cochains

Source: https://mathoverflow.net/questions/229941
Credit: @Kay0k1, @yhay81

The parent statement mo-229941 only compared homogeneous and inhomogeneous continuous
bar cocycles in degree 1 with trivial coefficients. This corrected edition states the
comparison in all degrees n : ℕ for any topological group G and any topological
G-module A (continuous DistribMulAction G A):

1. Continuous G-equivariant homogeneous n-cochains F : (Fin (n + 1) → G) → A
   correspond bijectively to continuous inhomogeneous n-cochains f : (Fin n → G) → A
   via toInhom and toHom.
2. This bijection intertwines the homogeneous bar coboundary dHom and the
   inhomogeneous bar coboundary dInhom in every degree n : ℕ, hence restricts to a
   bijection between continuous n-cocycles (dHom F = 0 and dInhom f = 0).

Not covered: model category structures on simplicial presheaves or continuous group
cohomology derived functors (the reference-request aspect of the MathOverflow question).
-/

namespace OMA.S_mo_229941_c2

/-- Partial product of the first i elements of g : Fin n → G. -/
def partialProd {G : Type} [Group G] : ∀ {n : ℕ}, (Fin n → G) → Fin (n + 1) → G
  | 0, _, _ => 1
  | _ + 1, g, i =>
      Fin.cases 1 (fun j => g 0 * partialProd (fun k => g k.succ) j) i

/-- Convert a homogeneous n-cochain F : (Fin (n + 1) → G) → A to an inhomogeneous
n-cochain f : (Fin n → G) → A. -/
def toInhom {G A : Type} [Group G] {n : ℕ}
    (F : (Fin (n + 1) → G) → A) (g : Fin n → G) : A :=
  F (partialProd g)

/-- Convert an inhomogeneous n-cochain f : (Fin n → G) → A to a G-equivariant
homogeneous n-cochain F : (Fin (n + 1) → G) → A. -/
def toHom {G A : Type} [Group G] [SMul G A] {n : ℕ}
    (f : (Fin n → G) → A) (x : Fin (n + 1) → G) : A :=
  x 0 • f (fun j : Fin n => (x j.castSucc)⁻¹ * x j.succ)

/-- Homogeneous bar coboundary d : C^n_hom(G, A) → C^{n+1}_hom(G, A). -/
def dHom {G A : Type} [AddCommGroup A] {n : ℕ}
    (F : (Fin (n + 1) → G) → A) (x : Fin (n + 2) → G) : A :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F (fun j => x (i.succAbove j))

/-- Face map multiplying adjacent entries j and j + 1 in g : Fin (n + 1) → G. -/
def mulFace {G : Type} [Mul G] {n : ℕ} (j : Fin n) (g : Fin (n + 1) → G) (k : Fin n) : G :=
  if k.val < j.val then g k.castSucc
  else if k.val = j.val then g j.castSucc * g j.succ
  else g k.succ

/-- Inhomogeneous bar coboundary d : C^n(G, A) → C^{n+1}(G, A). -/
def dInhom {G A : Type} [Mul G] [AddCommGroup A] [SMul G A] {n : ℕ}
    (f : (Fin n → G) → A) (g : Fin (n + 1) → G) : A :=
  g 0 • f (fun k => g k.succ) +
    (∑ j : Fin n, (-1 : ℤ) ^ (j.val + 1) • f (mulFace j g)) +
    (-1 : ℤ) ^ (n + 1) • f (fun k => g k.castSucc)

theorem main :
    ∀ {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
      [DistribMulAction G A] [ContinuousSMul G A] (n : ℕ),
      (∀ F : (Fin (n + 1) → G) → A,
        Continuous F → (∀ g x, F (fun i => g * x i) = g • F x) →
          Continuous (toInhom F) ∧ toHom (toInhom F) = F) ∧
      (∀ f : (Fin n → G) → A,
        Continuous f →
          Continuous (toHom f) ∧
          (∀ g x, toHom f (fun i => g * x i) = g • toHom f x) ∧
          toInhom (toHom f) = f) ∧
      (∀ f : (Fin n → G) → A, dHom (toHom f) = toHom (dInhom f)) ∧
      (∀ F : (Fin (n + 1) → G) → A,
        (∀ g x, F (fun i => g * x i) = g • F x) →
          toInhom (dHom F) = dInhom (toInhom F)) := by
  sorry

end OMA.S_mo_229941_c2
