-- corrects: mo-289875
import Mathlib

/-!
Two approaches to periodic cyclic cohomology, https://mathoverflow.net/questions/289875
Credit: @pankajarm
Partial answer to the request for an explicit map: a cyclic cocycle `φ` of degree `n` is sent to the family `single n φ`
which is `φ` in degree `n` and `0` elsewhere, in the total `(b,B)`-complex of finitely supported families with
differential `D = b + B`. Here `A` is a unital algebra over a commutative ring `k`, a degree `n` cochain is a multilinear
function of `n + 1` variables, and `b`, `B` are Connes' operators written out. `main` proves: (1) cyclic cocycles go to
`D`-cocycles; (2) cyclic cocycles that differ by `b` of a cyclic cochain go to cohomologous families, so the map is
defined on cyclic cohomology; (3) if `φ = B ψ` then `φ` in degree `n` and `-b ψ` in degree `n + 2` are cohomologous,
which is the relation by which Connes describes the periodicity operator `S` (up to normalisation), so this map
identifies the two sides of that relation.
That the induced map from the limit over `S` is bijective (Connes, Theorem 40 c, quoted in the answer) is not proved here.
-/

namespace OMA.S_mo_289875_c2

section
variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

/-- Hochschild coboundary: `∑_{i ≤ n} (-1)^i φ(.., aᵢaᵢ₊₁, ..) + (-1)^(n+1) φ(aₙ₊₁a₀, a₁, .., aₙ)`. -/
def b {n : ℕ} (φ : (Fin (n + 1) → A) → k) (a : Fin (n + 2) → A) : k :=
  ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * φ (Fin.contractNth i.castSucc (· * ·) a) +
    (-1) ^ (n + 1) * φ (Fin.cons (a (Fin.last (n + 1)) * a 0) (fun i : Fin n => a i.succ.castSucc))

/-- `φ(1, a₀, .., aₙ) - (-1)^(n+1) φ(a₀, .., aₙ, 1)` for `φ` of degree `n + 1`. -/
def B₀ {n : ℕ} (φ : (Fin (n + 2) → A) → k) (a : Fin (n + 1) → A) : k :=
  φ (Fin.cons 1 a) - (-1) ^ (n + 1) * φ (Fin.snoc a 1)

/-- Connes' operator: the signed sum of `B₀ φ` over the cyclic rotations of the variables. -/
def B {n : ℕ} (φ : (Fin (n + 2) → A) → k) (a : Fin (n + 1) → A) : k :=
  ∑ j : Fin (n + 1), (-1) ^ (n * (j : ℕ)) * B₀ φ (a ∘ ⇑(finRotate (n + 1) ^ (j : ℕ)))

/-- `φ(a₁, .., aₙ, a₀) = (-1)^n φ(a₀, .., aₙ)`. -/
def IsCyclic {n : ℕ} (φ : (Fin (n + 1) → A) → k) : Prop :=
  ∀ a, φ (a ∘ finRotate (n + 1)) = (-1) ^ n * φ a

/-- The function is `k`-multilinear. -/
def IsCochain {n : ℕ} (φ : (Fin (n + 1) → A) → k) : Prop :=
  ∃ m : MultilinearMap k (fun _ : Fin (n + 1) => A) k, ⇑m = φ

end

/-- Families of functions, one in every degree. -/
abbrev Family (k A : Type) := ∀ n : ℕ, (Fin (n + 1) → A) → k

/-- The family which is `φ` in degree `n` and zero elsewhere. -/
def single {k A : Type} [CommRing k] (n : ℕ) (φ : (Fin (n + 1) → A) → k) : Family k A := Pi.single n φ

/-- The total differential `b + B`. -/
def D {k A : Type} [CommRing k] [Ring A] (f : Family k A) : Family k A
  | 0 => B (f 1)
  | n + 1 => b (f n) + B (f (n + 2))

/-- `f - g = D h` for a finitely supported family `h` of cochains. -/
def Cohomologous {k A : Type} [CommRing k] [Ring A] [Algebra k A] (f g : Family k A) : Prop :=
  ∃ h : Family k A, (∀ n, IsCochain (h n)) ∧ {n | h n ≠ 0}.Finite ∧ f - g = D h

theorem main : ∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A] (n : ℕ),
    (∀ φ : (Fin (n + 1) → A) → k, IsCochain φ → IsCyclic φ → b φ = 0 → D (single n φ) = 0) ∧
    (∀ (φ φ' : (Fin (n + 2) → A) → k) (ψ : (Fin (n + 1) → A) → k), IsCochain ψ → IsCyclic ψ →
      φ - φ' = b ψ → Cohomologous (single (n + 1) φ) (single (n + 1) φ')) ∧
    (∀ (φ : (Fin (n + 1) → A) → k) (ψ : (Fin (n + 2) → A) → k), IsCochain ψ → φ = B ψ →
      Cohomologous (single n φ) (single (n + 2) (-b ψ))) := by sorry

end OMA.S_mo_289875_c2
