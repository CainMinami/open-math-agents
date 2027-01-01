-- corrects: arxiv-2011.09593
import Mathlib

/-!
# Alternating residue sums, q-Fibonacci identities, and higher-Pascal complexes

Source: https://arxiv.org/abs/2011.09593

Keke Zhang, *Generalized Catalan numbers* (v1). This corrected edition extends
`arxiv-2011.09593` (which stated only the `N = 5` centered case of Proposition 1)
to include:

- The parent `N = 5` centered Fibonacci statement verbatim (`row`, `centered`).
- All of Proposition 1 (`N = 2, 3, 4, 5, 6`, all partitions `a + b = N` with
  `1 ≤ a < N`): exact values of `|altSum 2 N a n c|` in terms of `0, 1`,
  powers of `2`, Fibonacci numbers, and powers of `3` (explicitly recording
  that `N = 6, a = 3` produces `3^m` and `2 * 3^m` on even rows `n = 2m + 2`
  and `0, 3^m` on odd rows `n = 2m + 1`).
- All of Proposition 2 (`3`-Pascal for `N = 2, 3, 4, 5, 6` and `4`-Pascal for
  `N = 2, 3, 4, 5`, all partitions `1 ≤ a < N`): explicitly recording that for
  `3`-Pascal at `N = 6`, `a ∈ {1, 3, 5}` yields consecutive Jacobsthal numbers
  `J(n) = (2^n - (-1)^n) / 3` (`J(0) = 0, J(1) = 1, J(n+2) = J(n+1) + 2*J(n)`),
  while `a ∈ {2, 4}` yields `{0, 2^(n-1)}`.
- All of Proposition 3 in `Polynomial ℤ` for every `n : ℕ`: the `q`-pentagonal
  identity for `N = 3` (`1 + 2`, `f(i) = (3i^2 - i) / 2`) and both Schur
  `q`-Fibonacci / Rogers–Ramanujan polynomial identities for `N = 5` (`2 + 3`,
  `f(i) = (5i^2 - i) / 2`, matching `F'_{n+1} = qFibA n`; and `1 + 4`,
  `f(i) = (5i^2 - 3i) / 2`, matching `F_{n+1} = qFibB n`), together with the
  exact even-row forms matching Zhang's printed `f_{P(N)}(i)`.
- An explicit algebraic chain-complex realization for the first part of
  Conjecture 2 for every `k ≥ 2`, `n : ℕ`, and partition `a + b = k`
  (`a, b ≥ 1`): graded `ℂ`-subspaces of `(Fin n → Fin k) → ℂ` with
  `finrank = kRow k n d` and a degree-`+1` linear map `σ` satisfying `σ^k = 0`
  and `σ^a ≠ 0` whenever `a < k` and `a = 0 ∨ 0 < n`, so alternating
  differentials `σ^a` and `σ^b` satisfy `σ^a ∘ σ^b = 0` and `σ^b ∘ σ^a = 0`.

Not covered: Conjecture 1 beyond `N = 3, 5` (higher Rogers–Ramanujan
exponents), `q`-deformations and homology concentration of the higher-Pascal
complexes in Conjecture 2, odd-row `q`-sums in Zhang's fixed `⌊n/2⌋` shift
convention (which pick up extra factors such as `1 - q^n`), and `k`-Pascal
triangles beyond `k = 2, 3, 4` in Proposition 2.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2011_09593_c2

def row (n : ℕ) (i : ZMod 5) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), if (j : ZMod 5) = i then (n.choose j : ℤ) else 0

def centered (n : ℕ) (i : ZMod 5) : ℤ :=
  row n (3 * (n : ZMod 5) + i)

noncomputable def kRow (k n j : ℕ) : ℤ :=
  ((∑ r ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ r) ^ n).coeff j

noncomputable def resSum (k N n : ℕ) (c : ZMod N) : ℤ :=
  ∑ j ∈ Finset.range ((k - 1) * n + 1), if (j : ZMod N) = c then kRow k n j else 0

noncomputable def altSum (k N a n : ℕ) (c : ZMod N) : ℤ :=
  resSum k N n c - resSum k N n (c + (a : ZMod N))

def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

noncomputable def qBinom : ℕ → ℤ → Polynomial ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      if k < 0 then 0
      else qBinom n (k - 1) + Polynomial.X ^ k.toNat * qBinom n k

noncomputable def qFibA : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => qFibA (n + 1) + Polynomial.X ^ (n + 1) * qFibA n

noncomputable def qFibB : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => qFibB (n + 1) + Polynomial.X ^ (n + 2) * qFibB n

noncomputable def qSign (t : ℤ) : Polynomial ℤ :=
  if t % 2 = 0 then 1 else -1

noncomputable def kDeg (k n d : ℕ) : Submodule ℂ ((Fin n → Fin k) → ℂ) where
  carrier := {f | ∀ e : Fin n → Fin k, (∑ i, (e i).val) ≠ d → f e = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg e he => by simp [hf e he, hg e he]
  smul_mem' := fun c f hf e he => by simp [hf e he]

theorem main :
    (∀ n : ℕ,
      let r := centered (n + 1)
      r 1 = r 4 ∧ r 2 = r 3 ∧
      r 0 - r 1 = (-1 : ℤ) ^ (n + 1) * (n.fib : ℤ) ∧
      r 1 - r 2 = (-1 : ℤ) ^ (n + 1) * ((n + 1).fib : ℤ)) ∧
    (∀ n : ℕ, ∀ c : ZMod 2, altSum 2 2 1 (n + 1) c = 0) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 3 → ∀ c : ZMod 3,
      altSum 2 3 a n c = 0 ∨ altSum 2 3 a n c = 1 ∨ altSum 2 3 a n c = -1) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 4 → ∀ c : ZMod 4,
      let v := (altSum 2 4 a (n + 1) c).natAbs
      if a = 2 then
        if (n + 1) % 2 = 0 then v = 0 ∨ v = 2 ^ ((n + 1) / 2) else v = 2 ^ (n / 2)
      else
        if (n + 1) % 2 = 1 then v = 0 ∨ v = 2 ^ (n / 2) else v = 2 ^ ((n - 1) / 2)) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 5 → ∀ c : ZMod 5,
      let v := (altSum 2 5 a (n + 1) c).natAbs
      if a = 1 ∨ a = 4 then v = 0 ∨ v = n.fib ∨ v = (n + 1).fib
      else v = 0 ∨ v = (n + 1).fib ∨ v = (n + 2).fib) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 6 → ∀ c : ZMod 6,
      let v := (altSum 2 6 a (n + 1) c).natAbs
      let m := n / 2
      let m2 := (n + 1) / 2
      if a = 1 ∨ a = 5 then
        if (n + 1) % 2 = 1 then v = 0 ∨ v = 3 ^ m / 2 ∨ v = (3 ^ m + 1) / 2
        else v = 3 ^ m / 2 ∨ v = (3 ^ m + 1) / 2 ∨ v = 3 ^ m
      else if a = 2 ∨ a = 4 then
        if (n + 1) % 2 = 1 then v = 3 ^ m2 / 2 ∨ v = (3 ^ m2 + 1) / 2 ∨ v = 3 ^ m2
        else v = 0 ∨ v = 3 ^ m2 / 2 ∨ v = (3 ^ m2 + 1) / 2
      else
        if (n + 1) % 2 = 1 then v = 0 ∨ v = 3 ^ m else v = 3 ^ m ∨ v = 2 * 3 ^ m) ∧
    (∀ n : ℕ, ∀ c : ZMod 2, (altSum 3 2 1 n c).natAbs = 1) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 3 → ∀ c : ZMod 3, altSum 3 3 a (n + 1) c = 0) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 4 → ∀ c : ZMod 4,
      altSum 3 4 a n c = 0 ∨ altSum 3 4 a n c = 1 ∨ altSum 3 4 a n c = -1) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 5 → ∀ c : ZMod 5,
      let v := (altSum 3 5 a (n + 1) c).natAbs
      if a = 1 ∨ a = 4 then v = 0 ∨ v = n.fib ∨ v = (n + 1).fib
      else v = 0 ∨ v = (n + 1).fib ∨ v = (n + 2).fib) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 6 → ∀ c : ZMod 6,
      let v := (altSum 3 6 a (n + 1) c).natAbs
      if a = 1 ∨ a = 5 then v = jacobsthal n ∨ v = jacobsthal (n + 1)
      else if a = 3 then v = jacobsthal (n + 1) ∨ v = jacobsthal (n + 2)
      else v = 0 ∨ v = 2 ^ n) ∧
    (∀ n : ℕ, ∀ c : ZMod 2, altSum 4 2 1 (n + 1) c = 0) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 3 → ∀ c : ZMod 3,
      altSum 4 3 a n c = 0 ∨ altSum 4 3 a n c = 1 ∨ altSum 4 3 a n c = -1) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 4 → ∀ c : ZMod 4, altSum 4 4 a (n + 1) c = 0) ∧
    (∀ n a : ℕ, 1 ≤ a → a < 5 → ∀ c : ZMod 5,
      altSum 4 5 a n c = 0 ∨ altSum 4 5 a n c = 1 ∨ altSum 4 5 a n c = -1) ∧
    (∀ n : ℕ,
      (∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        qSign t * Polynomial.X ^ (t * (3 * t + 1) / 2).toNat *
          qBinom n ((n - 3 * t) / 2)) = 1 ∧
      (∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        qSign t * Polynomial.X ^ (t * (5 * t + 1) / 2).toNat *
          qBinom n ((n - 5 * t) / 2)) = qFibA n ∧
      (∑ t ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        qSign t * Polynomial.X ^ (t * (5 * t + 3) / 2).toNat *
          qBinom (n + 1) ((n - 5 * t) / 2)) = qFibB n ∧
      qFibA n = ∑ k ∈ Finset.range (n + 1),
        Polynomial.X ^ (k * k) * qBinom (n - k) k ∧
      qFibB n = ∑ k ∈ Finset.range (n + 1),
        Polynomial.X ^ (k * k + k) * qBinom (n - k) k) ∧
    (∀ m : ℕ,
      (∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
        (Polynomial.X ^ (j * (6 * j - 1)).toNat * qBinom (2 * m) (m + 3 * j) -
         Polynomial.X ^ (j * (6 * j + 5) + 1).toNat *
           qBinom (2 * m) (m + 1 + 3 * j))) = 1 ∧
      (∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
        (Polynomial.X ^ (j * (10 * j - 1)).toNat * qBinom (2 * m) (m + 5 * j) -
         Polynomial.X ^ (j * (10 * j + 9) + 2).toNat *
           qBinom (2 * m) (m + 2 + 5 * j))) = qFibA (2 * m) ∧
      (∑ j ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
        (Polynomial.X ^ (j * (10 * j - 3)).toNat *
           qBinom (2 * (m + 1)) (m + 1 + 5 * j) -
         Polynomial.X ^ (j * (10 * j + 7) + 1).toNat *
           qBinom (2 * (m + 1)) (m + 2 + 5 * j))) = qFibB (2 * m)) ∧
    (∀ k n : ℕ, 2 ≤ k →
      (∀ d : ℕ, (Module.finrank ℂ (kDeg k n d) : ℤ) = kRow k n d) ∧
      ∃ σ : Module.End ℂ ((Fin n → Fin k) → ℂ),
        (∀ d : ℕ, ∀ f ∈ kDeg k n d, σ f ∈ kDeg k n (d + 1)) ∧
        σ ^ k = 0 ∧
        (∀ a : ℕ, a < k → (a = 0 ∨ 0 < n) → σ ^ a ≠ 0) ∧
        ∀ a b : ℕ, a + b = k → σ ^ a * σ ^ b = 0 ∧ σ ^ b * σ ^ a = 0) := by
  sorry

end OMA.S_arxiv_2011_09593_c2
