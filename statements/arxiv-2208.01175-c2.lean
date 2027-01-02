-- corrects: arxiv-2208.01175
import Mathlib

/-!
Plabic links, quivers, and skein relations, https://arxiv.org/abs/2208.01175
Authors: Pavel Galashin, Thomas Lam.

Question: "We conjecture an equality between the top a-degree coefficient of the HOMFLY polynomial of a plabic graph
link and the point count polynomial of its planar dual quiver." Conjecture 2.8: R(Q_G; q) = (q - 1)^(c(G) - 1) P^top(q),
where P^top is the top a-degree term of the HOMFLY polynomial at a = q^(-1/2), z = q^(1/2) - q^(-1/2).

Partial answer: `main` proves the equality for the plabic fences with two strands and n + 1 bridges, for every n >= 0
and every prime power q. The link is the closure of the braid sigma_1^(n+1), that is the torus link T(2, n+1), the
quiver is the type A_n quiver, and c(G) = 1. This family is contained in Theorem 2.9 of the paper (plabic fences are
leaf recurrent); the conjecture for all simple plabic graphs stays open.

Model. HOMFLY side: `homfly z k` is the HOMFLY polynomial of T(2, k) as a Laurent polynomial in a = T over the reals, at a
fixed real z, computed by the skein relation a P(T(2,k+2)) - a^(-1) P(T(2,k)) = z P(T(2,k+1)) from the two-component unlink
(k = 0) and the unknot (k = 1). Point count side: `Points K n` is the set of K-points of the cluster variety of the
quiver 1 -> 2 -> ... -> n -> n+1 with the vertex n+1 frozen, in its acyclic presentation: x_i x'_i = x_(i-1) + x_(i+1)
for 1 <= i <= n, with x_0 = 1 and x_(n+1) not zero. This extension is really full rank with one frozen vertex, so the
paper's R(A_n; q) is the number of these points divided by q - 1. That the plabic graph gives this link and this quiver,
and that this presentation is the cluster algebra, are facts taken from the paper and from Berenstein, Fomin and
Zelevinsky; they are not formalised.
The parent had only an identity for the independent set formula of R(A_n; q), with neither links nor points.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2208_01175_c2

open LaurentPolynomial

/-- The HOMFLY polynomial of the closure of `σ₁ ^ k`, in the variable `a = T 1`, by the skein relation. -/
noncomputable def homfly (z : ℝ) : ℕ → ℝ[T;T⁻¹]
  | 0 => C z⁻¹ * (T 1 - T (-1))
  | 1 => 1
  | k + 2 => T (-1) * (T (-1) * homfly z k + C z * homfly z (k + 1))

/-- The term of highest degree of `P` is `c * a ^ d`. -/
def IsTop (P : ℝ[T;T⁻¹]) (d : ℤ) (c : ℝ) : Prop := P.coeff d = c ∧ c ≠ 0 ∧ ∀ j, d < j → P.coeff j = 0

/-- The points over `K` of the cluster variety of `A_n` with one frozen vertex; `p.1 i = x_i`, `p.2 i = x'_(i+1)`. -/
def Points (K : Type) [Field K] (n : ℕ) : Type :=
  {p : (Fin (n + 2) → K) × (Fin n → K) // p.1 0 = 1 ∧ p.1 (Fin.last (n + 1)) ≠ 0 ∧
    ∀ i : Fin n, p.1 i.succ.castSucc * p.2 i = p.1 i.castSucc.castSucc + p.1 i.succ.succ}

theorem main :
    (∀ z : ℝ, z ≠ 0 → ∀ k, T 1 * homfly z (k + 2) - T (-1) * homfly z k = C z * homfly z (k + 1)) ∧
    ∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (q s : ℝ), q = Fintype.card K → 0 < s → s ^ 2 = q →
      ∃ (d : ℤ) (c : ℝ), IsTop (homfly (s - s⁻¹) (n + 1)) d c ∧
        (Nat.card (Points K n) : ℝ) / (q - 1) = s⁻¹ ^ d * c := by sorry

end OMA.S_arxiv_2208_01175_c2
