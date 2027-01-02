-- corrects: mo-430264
import Mathlib

/-!
Non-existence of idempotent via evaluation of higher order cocycle on a tuple of idempotents, https://mathoverflow.net/questions/430264
Credit: @pankajarm
`A` is an algebra over a field `K` of characteristic 0, an `n`-cochain is a `K`-multilinear form in `n + 1` variables from
`A`, `b` is the Hochschild coboundary, and `e` is an idempotent. Proved for every `n`: (1) a Hochschild cocycle of odd
degree is zero at `(e, ..., e)`, so only even degrees can detect idempotents; (2) if `ψ` is a cyclic cochain of odd degree
then `b ψ` is zero at `(e, ..., e)`; (3) if `φ` is a cyclic cocycle of even degree and `x = e x + x e` (the
equation of a tangent vector to a curve of idempotents at `e`), then `φ` is zero on `(e, ..., x, ..., e)` with `x` in any
place, the infinitesimal form of Connes' constancy statement quoted in the question for degree 2; (4) if the group `Γ`
has the unique product property, every idempotent of `K[Γ]` is 0 or 1, without using any cocycle.
Background result: these facts are known or standard. The question asks for a torsion-free group where the trace fails
and a higher cocycle works, and no such group is given here; reduced group C*-algebras are not treated.
-/

namespace OMA.S_mo_430264_c2

/-- The Hochschild coboundary of an `n`-cochain: the alternating sum of the values at the tuples with two neighbours
multiplied, the last term using `a_(n+1) * a_0`. -/
def b {A K : Type} [Ring A] [Field K] {n : ℕ} (φ : (Fin (n + 1) → A) → K) (a : Fin (n + 2) → A) : K :=
  (∑ j : Fin (n + 1), (-1) ^ (j : ℕ) * φ (j.castSucc.contractNth (· * ·) a)) +
    (-1) ^ (n + 1) * φ (Fin.cons (a (Fin.last (n + 1)) * a 0) fun i : Fin n => a i.succ.castSucc)

/-- `φ (a_1, ..., a_n, a_0) = (-1)^n φ (a_0, ..., a_n)`. -/
def IsCyclic {A K : Type} [Field K] {n : ℕ} (φ : (Fin (n + 1) → A) → K) : Prop :=
  ∀ a : Fin (n + 1) → A, φ (fun i => a (i + 1)) = (-1) ^ n * φ a

theorem main :
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ (A : Type) [Ring A] [Algebra K A] (e : A), e * e = e → ∀ n : ℕ,
        (Odd n → ∀ φ : MultilinearMap K (fun _ : Fin (n + 1) => A) K,
          (∀ a, b φ a = 0) → φ (fun _ => e) = 0) ∧
        (Odd n → ∀ ψ : MultilinearMap K (fun _ : Fin (n + 1) => A) K,
          IsCyclic ψ → b ψ (fun _ => e) = 0) ∧
        (Even n → ∀ φ : MultilinearMap K (fun _ : Fin (n + 1) => A) K,
          IsCyclic φ → (∀ a, b φ a = 0) → ∀ x : A, e * x + x * e = x →
            ∀ i : Fin (n + 1), φ (Function.update (fun _ => e) i x) = 0)) ∧
      (∀ (Γ : Type) [Group Γ] [UniqueProds Γ] (e : MonoidAlgebra K Γ), e * e = e → e = 0 ∨ e = 1) := by sorry

end OMA.S_mo_430264_c2
