-- corrects: arxiv-2207.03685
import Mathlib

/-!
Coloured sl_r invariants of torus knots and characters of W_r algebras, https://arxiv.org/abs/2207.03685
Author: Shashank Kanade.

Question: "At the end, we formulate a conjecture on limits for p < r." Conjecture 6.6: for coprime 2 <= p < p' and
p < r, the invariants of the torus knot T(p, p') coloured by L_r(n Lambda_1), divided by their trailing monomials, tend
as n -> infinity to
  prod over positive roots of sl_(r-p) of (1 - q^(alpha, delta)) / (the same product for sl_r)
  times (q; q)_infinity^(p-1) chi_(0,0)^(p,p,p').

Partial answer: `main` proves this for p = 2, for every r >= 3 and every odd p' >= 3. It also proves that the monomial
`trail` used here is the trailing one: the quotient tends to 1 as q -> 0. The paper has the case p = 2, r = 3
(Theorem 6.5); we did not check whether p = 2 with r >= 4 is in the literature. The case p >= 3 stays open.

Model. The limit in n is taken for each real q in (0, 1), not coefficient by coefficient. `jones` is the Rosso-Jones
formula (4.6) of the paper with writhe p p' framing: the sum over mu of (multiplicity of L(mu) in the second Adams
operation on L_r(n Lambda_1)) * (quantum dimension) * (twist)^(p'/2). For p = 2 we use the standard plethysm
p_2[h_n] = sum_(k=0..n) (-1)^k s_(2n-k, k) for these multiplicities; formula (4.6) and this plethysm are the definition of
`jones`, they are not derived from a diagram of the knot. Weights are partitions with entries indexed from 0, a positive
root is a pair a < b < r, and (alpha, delta) = b - a. `charSum` is (q; q)_infinity chi_(0,0)^(2,2,p') as given by formula (3.3).
The parent stated Lemma 3.1 of the paper, a lattice fact, not the conjecture.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2207_03685_c2

open Filter Topology Finset

/-- The partition `(2n - k, k, 0, 0, ...)`. -/
def wt (n k : ℕ) (i : ℕ) : ℝ := if i = 0 then 2 * n - k else if i = 1 then k else 0

/-- `(l, δ)`, where the Weyl vector `δ` has entries `(r - 1) / 2 - i`. -/
noncomputable def pairing (r : ℕ) (l : ℕ → ℝ) : ℝ := ∑ i ∈ range r, l i * (((r : ℝ) - 1) / 2 - i)

/-- `(1/2) (l, l + 2 δ)` for the sum-zero projection of `l`; the twist acts on `L(l)` by `q` to this power. -/
noncomputable def twist (r : ℕ) (l : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range r, l i ^ 2 - (∑ i ∈ range r, l i) ^ 2 / r) / 2 + pairing r l

/-- The quantum dimension of the `sl_r` module `L(l)`, formula (4.3). -/
noncomputable def qdim (r : ℕ) (l : ℕ → ℝ) (q : ℝ) : ℝ :=
  ∏ b ∈ range r, ∏ a ∈ range b,
    (q ^ ((l a - l b + ((b : ℝ) - a)) / 2) - q ^ (-((l a - l b + ((b : ℝ) - a)) / 2))) /
      (q ^ (((b : ℝ) - a) / 2) - q ^ (-(((b : ℝ) - a) / 2)))

/-- The invariant of `T(2, p')` coloured by `L_r(n Λ₁)`, by the Rosso-Jones formula. -/
noncomputable def jones (r p' n : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (-1) ^ k * qdim r (wt n k) q * (q ^ twist r (wt n k)) ^ ((p' : ℝ) / 2)

/-- The trailing monomial of `jones r p' n`. -/
noncomputable def trail (r p' n : ℕ) (q : ℝ) : ℝ :=
  (-1) ^ n * q ^ ((p' : ℝ) / 2 * twist r (wt n n) - pairing r (wt n n))

/-- The product of `1 - q ^ (α, δ)` over the positive roots of `sl_r`. -/
noncomputable def rootProd (r : ℕ) (q : ℝ) : ℝ := ∏ b ∈ range r, ∏ a ∈ range b, (1 - q ^ (b - a))

/-- `(q; q)_∞ χ_{0,0}^{2,2,p'}`: formula (3.3) for `sl₂`, `α = m α₁`, with one term for each element of the Weyl group. -/
noncomputable def charSum (p' : ℕ) (q : ℝ) : ℝ :=
  ∑' m : ℤ, (q ^ (2 * p' * m ^ 2 - p' * m + 2 * m) - q ^ (2 * p' * m ^ 2 - p' * m - 2 * m + 1))

theorem main : ∀ r p' : ℕ, 3 ≤ r → Odd p' → 3 ≤ p' →
    (∀ q : ℝ, 0 < q → q < 1 → Tendsto (fun n => jones r p' n q / trail r p' n q) atTop
      (𝓝 (rootProd (r - 2) q / rootProd r q * charSum p' q))) ∧
    ∀ n : ℕ, Tendsto (fun q => jones r p' n q / trail r p' n q) (𝓝[>] 0) (𝓝 1) := by sorry

end OMA.S_arxiv_2207_03685_c2
