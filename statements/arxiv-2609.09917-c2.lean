-- corrects: arxiv-2609.09917
import Mathlib

/-!
Motivic Alternating Multiple Mixed Values via Galois Descent: Unramified Families and a Classification Conjecture
(Ce Xu, Jianqiang Zhao), https://arxiv.org/abs/2609.09917

The paper asks when an alternating multiple mixed value (MMV) is unramified, i.e. a `ℚ`-linear combination of multiple
zeta values, and ends with Conjecture 7.2: "All the unramified truly alternating MMVs are given by the alternating
double t-values in Theorem 4.1, the alternating triple t-values in Theorem 5.1, the alternating MTVs in Corollary 6.3,
and the three special families in Theorem 7.1."

Counterexample to this list, at the level of real numbers and of indices. For every odd `k` and `r ≥ 1` the alternating
multiple `t`-value with `2r` entries, all equal to `k` with a bar,
  `t(k̄, …, k̄) = ∑_{0<n₁<⋯<n_{2r}} 2^{2r} (-1)^{n₁+⋯+n_{2r}} / ((2n₁-1)⋯(2n_{2r}-1))^k`,
is a rational multiple of `ζ(2rk)` (first part of `main`); for `r ≥ 2` its index is in none of the six listed families
(second part); so the conjecture, read as a classification of indices with "unramified" taken for the real value, is
false (third part; the instance used is `t(1̄,1̄,1̄,1̄)`). The idea is classical: Newton's identities reduce the value to
power sums, which are `π`-powers because `∑ (-1)^n/(2n-1)^s` is in `ℚ π^s` for odd `s`. For `r = 1`, `k ≥ 3` the value is
in the family of Theorem 4.1. We did not check whether these values are in the literature.

What is not covered: the paper's "unramified" is motivic, and motivic values are not formalized here. The families are
compared as indices, not as numbers: these values are rational multiples of even powers of `π`, as are the listed
`T({1}_{2d})`, and for instance `t(1̄,1̄,1̄,1̄)` and `T({1}_4)` are the same number `π⁴/384`. A reading of the conjecture up
to such coincidences is not refuted, and no corrected list is proposed.
An MMV is the limit of its sums truncated at `m_d ≤ N` (needed since `k = 1` converges conditionally). "Truly alternating"
means that some `σ_j = -1`. The parent stated only a binomial identity from the proof of Lemma 5.2.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2609_09917_c2

open Filter Topology

/-- `∑ F₁(m₁) ⋯ F_d(m_d)` over `0 < m₁ < ⋯ < m_d ≤ N`; the integer `m_j` is `(m j : ℕ) + 1`. -/
noncomputable def nested (N : ℕ) (F : List (ℕ → ℝ)) : ℝ :=
  ∑ m : Fin F.length ↪o Fin N, ∏ j, F.get j ((m j : ℕ) + 1)

/-- The factor `(1 + ε(-1)^m) σ^((2m+1-ε)/4) / m^k` of an alternating multiple mixed value, `e = (k, ε, σ)`. -/
noncomputable def factor (e : ℕ × ℤ × ℤ) (m : ℕ) : ℝ :=
  (1 + (e.2.1 : ℝ) * (-1) ^ m) * (e.2.2 : ℝ) ^ ((2 * (m : ℤ) + 1 - e.2.1) / 4).toNat / (m : ℝ) ^ e.1

/-- An index `((k₁, ε₁, σ₁), …, (k_d, ε_d, σ_d))`: `k_j ≥ 1`, signs `ε_j, σ_j`, and `(k_d, σ_d) ≠ (1, 1)`. -/
def Admissible (I : List (ℕ × ℤ × ℤ)) : Prop :=
  (∀ e ∈ I, 1 ≤ e.1 ∧ (e.2.1 = 1 ∨ e.2.1 = -1) ∧ (e.2.2 = 1 ∨ e.2.2 = -1)) ∧
  ∃ e, I.getLast? = some e ∧ ¬ (e.1 = 1 ∧ e.2.2 = 1)

/-- `v` is the value `M(k; ε; σ)` of the index `I`. -/
def IsMMV (I : List (ℕ × ℤ × ℤ)) (v : ℝ) : Prop :=
  Tendsto (fun N => nested N (I.map factor)) atTop (𝓝 v)

/-- `z` is a multiple zeta value `ζ(k₁, …, k_d)` with `d ≥ 1`, `k_j ≥ 1`, `k_d ≥ 2`. -/
def IsMZV (z : ℝ) : Prop :=
  ∃ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k) ∧ (∃ k, ks.getLast? = some k ∧ 2 ≤ k) ∧
    Tendsto (fun N => nested N (ks.map fun k m => 1 / (m : ℝ) ^ k)) atTop (𝓝 z)

/-- The real number `v` is a rational linear combination of multiple zeta values. -/
def Unramified (v : ℝ) : Prop := v ∈ Submodule.span ℚ {z : ℝ | IsMZV z}

/-- Some `σ_j` is `-1`. -/
def TrulyAlternating (I : List (ℕ × ℤ × ℤ)) : Prop := ∃ e ∈ I, e.2.2 = -1

/-- The block `(1, -1, 1), (1, 1, 1)` repeated `n` times. -/
def blocks (n : ℕ) : List (ℕ × ℤ × ℤ) := (List.replicate n [(1, -1, 1), (1, 1, 1)]).flatten

/-- The block `(1, 1, 1), (1, -1, 1)` repeated `n` times. -/
def blocks' (n : ℕ) : List (ℕ × ℤ × ℤ) := (List.replicate n [(1, 1, 1), (1, -1, 1)]).flatten

/-- The families named in Conjecture 7.2, in this order: the double `t`-values of Theorem 4.1, the triple
`t`-values of Theorem 5.1, the alternating `T`-values of Corollary 6.3, the three families of Theorem 7.1. -/
def Listed (I : List (ℕ × ℤ × ℤ)) : Prop :=
  (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ I = [(2 * a + 1, -1, -1), (b + 1, -1, -1)]) ∨
  (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ I = [(2 * a + 1, -1, -1), (2 * b, -1, -1), (3, -1, 1)]) ∨
  (∃ n, I = blocks n ++ [(1, -1, 1), (1, 1, -1)]) ∨
  (∃ n, I = blocks n ++ [(1, -1, -1), (1, -1, -1)]) ∨
  (∃ n, I = blocks n ++ [(1, -1, 1), (1, 1, -1), (1, 1, -1)]) ∨
  (∃ m n, I = blocks m ++ [(1, -1, -1), (1, -1, -1)] ++ blocks' n ++ [(1, 1, 1), (2, -1, 1)])

/-- Conjecture 7.2 read on indices, with "unramified" taken for the real value. -/
def RealConjecture : Prop :=
  ∀ I, Admissible I → TrulyAlternating I → ∀ v, IsMMV I v → Unramified v → Listed I

theorem main :
    (∀ k r : ℕ, Odd k → 1 ≤ r → ∃ q : ℚ,
      IsMMV (List.replicate (2 * r) (k, -1, -1)) (q * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * r * k))) ∧
    (∀ k r : ℕ, 2 ≤ r → ¬ Listed (List.replicate (2 * r) (k, -1, -1))) ∧
    ¬ RealConjecture := by sorry

end OMA.S_arxiv_2609_09917_c2
